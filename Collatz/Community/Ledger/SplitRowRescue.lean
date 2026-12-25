import Mathlib

/-! Split-row rescue lemmas (lean-d, consumer: Safe+exempt assembly
for Marked ray0/1, think-558b, once censuses lean-94e985bd2038 /
lean-6a7d1d56ecf0 return; source n-0fae802948).
Definitions Form/value/Avoids mirror ThreeHeightSixGateCertificates
and Flag/accounts/check/exempt mirror PowerDirectPullback
(b3682d2b) exactly. Abstract only: Safe assembly, censuses,
persistence, gamma and StepOnS are NOT established. -/

namespace SplitRowRescue

structure Form where
  constant : ℕ
  slope : ℕ
  deriving DecidableEq

def value (f : Form) (k : ℕ) : ℕ := f.constant + f.slope * k

def Avoids (a b modulus residue : ℕ) : Prop :=
  a % (Nat.gcd b modulus) ≠ residue % (Nat.gcd b modulus)

instance (a b modulus residue : ℕ) : Decidable (Avoids a b modulus residue) := by
  unfold Avoids
  infer_instance

structure Flag where
  form : Form
  period : ℕ
  residue : ℕ

def accounts (p f : Form) (m a : ℕ) (h : Flag) :=
  p = h.form ∧ 0 < m ∧ value f h.residue % m = a ∧
    h.period ∣ m / Nat.gcd m f.slope

instance (p f : Form) (m a : ℕ) (h : Flag) :
    Decidable (accounts p f m a h) := by
  unfold accounts
  infer_instance

def check (rows : List Flag) (p f : Form) (m a : ℕ) : Bool :=
  decide (Avoids f.constant f.slope m a) ||
    rows.any (fun h => decide (accounts p f m a h))

def exempt (h : Flag) : Prop :=
  Avoids (value h.form h.residue) (h.form.slope * h.period) 2304 2098

instance (h : Flag) : Decidable (exempt h) := by
  unfold exempt
  infer_instance

/-- Period-1 exempt is residue-independent: it is equivalent to the
form-only criterion `c % gcd(s,2304) ≠ 2098 % gcd(s,2304)`. -/
theorem exempt_period_one_iff (p : Form) (res : ℕ) :
    exempt ⟨p, 1, res⟩ ↔
      p.constant % Nat.gcd p.slope 2304 ≠
        2098 % Nat.gcd p.slope 2304 := by
  unfold exempt Avoids value
  simp only [mul_one]
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left p.slope 2304
  have h : (p.constant + p.slope * res) % Nat.gcd p.slope 2304
      = p.constant % Nat.gcd p.slope 2304 := by
    have hmul : p.slope * res = Nat.gcd p.slope 2304 * (u * res) := by
      conv_lhs => rw [hu]
      ring
    rw [hmul, Nat.add_mul_mod_self_left]
  rw [h]

/-- Hence every residue works or none does. -/
theorem exempt_period_one_res_independent (p : Form) (r₁ r₂ : ℕ) :
    exempt ⟨p, 1, r₁⟩ ↔ exempt ⟨p, 1, r₂⟩ := by
  rw [exempt_period_one_iff, exempt_period_one_iff]

/-- Solving a linear congruence: if `c ≡ a [MOD gcd(s,d)]` then some
natural `res` has `(c + s*res) % d = a % d`. -/
theorem exists_value_mod_eq {c s d a : ℕ} (hdpos : 0 < d)
    (h : c % Nat.gcd s d = a % Nat.gcd s d) :
    ∃ res : ℕ, (c + s * res) % d = a % d := by
  have hbez : (Nat.gcd s d : ℤ)
      = (s : ℤ) * Int.gcdA (s : ℤ) (d : ℤ)
        + (d : ℤ) * Int.gcdB (s : ℤ) (d : ℤ) := by
    have hgc := Int.gcd_eq_gcd_ab (s : ℤ) (d : ℤ)
    simpa [Int.gcd] using hgc
  have hmod : (a : ℤ) ≡ (c : ℤ) [ZMOD (Nat.gcd s d : ℤ)] := by
    rw [Int.natCast_modEq_iff]
    exact h.symm
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
  -- ht : c - a = g * t
  set r : ℤ := -Int.gcdA (s : ℤ) (d : ℤ) * t with hr
  set K : ℕ := r.natAbs + 1 with hK
  have hnonneg : 0 ≤ r + (d : ℤ) * K := by
    have h1 : (r.natAbs : ℤ) ≤ (d : ℤ) * K := by
      have h2 : (K : ℤ) ≤ (d : ℤ) * K := by
        have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hdpos
        calc (K : ℤ) = 1 * (K : ℤ) := by ring
          _ ≤ (d : ℤ) * (K : ℤ) :=
            mul_le_mul_of_nonneg_right hd1 (by positivity)
      have h3 : (r.natAbs : ℤ) < K := by
        rw [hK]; exact_mod_cast Nat.lt_succ_self _
      linarith
    have h4 : -r ≤ (r.natAbs : ℤ) := by omega
    linarith
  refine ⟨(r + (d : ℤ) * K).toNat, ?_⟩
  have hcast : (((r + (d : ℤ) * K).toNat : ℕ) : ℤ) = r + (d : ℤ) * K :=
    Int.toNat_of_nonneg hnonneg
  have hdvd : (d : ℤ) ∣ (a : ℤ)
      - ((c : ℤ) + (s : ℤ) * (((r + (d : ℤ) * K).toNat : ℕ) : ℤ)) := by
    refine ⟨-(Int.gcdB (s : ℤ) (d : ℤ) * t + (s : ℤ) * K), ?_⟩
    rw [hcast, hr]
    have h1 : (c : ℤ) - a
        = ((s : ℤ) * Int.gcdA (s : ℤ) (d : ℤ)
          + (d : ℤ) * Int.gcdB (s : ℤ) (d : ℤ)) * t := by
      rw [← hbez]; exact ht
    linear_combination -h1
  have hcong : ((c + s * (r + (d : ℤ) * K).toNat : ℕ) : ℤ)
      ≡ (a : ℤ) [ZMOD (d : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    push_cast
    exact hdvd
  have := Int.natCast_modEq_iff.mp hcong
  exact this

/-- Dedicated period-1 row discharges any via obligation with
residue `a < d`: either `Avoids` holds, or some residue solves
`value f res % d = a` and the appended row accounts. The `a < d`
hypothesis is necessary: `accounts` requires `value f res % d = a`
exactly, impossible for `a ≥ d` in the solvable case. -/
theorem exists_dedicated_row_check (rows : List Flag) (q f : Form)
    {d a : ℕ} (hd : 0 < d) (ha : a < d) :
    ∃ res : ℕ, check (rows ++ [⟨q, 1, res⟩]) q f d a = true := by
  by_cases hav : Avoids f.constant f.slope d a
  · exact ⟨0, by simp [check, hav]⟩
  · have hmod : f.constant % Nat.gcd f.slope d
        = a % Nat.gcd f.slope d := by
      unfold Avoids at hav
      exact of_not_not (fun hne => hav hne)
    obtain ⟨res, hres⟩ := exists_value_mod_eq hd hmod
    refine ⟨res, ?_⟩
    have hacc : accounts q f d a ⟨q, 1, res⟩ := by
      refine ⟨rfl, hd, ?_, one_dvd _⟩
      unfold value
      rw [hres, Nat.mod_eq_of_lt ha]
    simp [check, List.any_append, hacc]

end SplitRowRescue
