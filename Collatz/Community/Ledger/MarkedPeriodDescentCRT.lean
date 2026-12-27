import Mathlib

namespace CollatzConjecture.MarkedPeriodDescentCRT

/-- Abstract core for lean-23124c9b4aed.
(1) A dedicated row `(d', res)` accounts a check obligation with
value `c + s * res`, target `a`, modulus `d` iff
`c + s * res ≡ a [MOD d]` and `d' ∣ d / Nat.gcd d s`;
corollaries `d' ≤ d` and `d' = d → Nat.gcd d s = 1` (for `d > 0`).
(2) Two-obligation row sharing: a common residue
`res ≡ A₁ [ZMOD L₁]`, `res ≡ A₂ [ZMOD L₂]` exists iff
`A₁ ≡ A₂ [ZMOD Int.gcd L₁ L₂]` (pairwise CRT compatibility).
Identification with PowerDirectPullback check/Avoids, solution
classes `Aᵢ`, and `Lᵢ = Mᵢ / gcd(Mᵢ, sᵢ)` in situ are explicit
unproved links, not established here. -/

def accounts (c s d a d' res : ℕ) : Prop :=
  c + s * res ≡ a [MOD d] ∧ d' ∣ d / Nat.gcd d s

theorem accounts_iff {c s d a d' res : ℕ} :
    accounts c s d a d' res
      ↔ c + s * res ≡ a [MOD d] ∧ d' ∣ d / Nat.gcd d s :=
  Iff.rfl

theorem d'_le_of_accounts {c s d a d' res : ℕ} (hd : 0 < d)
    (h : accounts c s d a d' res) : d' ≤ d := by
  have hpos : 0 < d / Nat.gcd d s :=
    Nat.div_pos (Nat.gcd_le_left s hd) (Nat.gcd_pos_of_pos_left s hd)
  exact le_trans (Nat.le_of_dvd hpos h.2) (Nat.div_le_self d _)

theorem gcd_eq_one_of_d'_eq {c s d a res : ℕ} (hd : 0 < d)
    (h : accounts c s d a d res) : Nat.gcd d s = 1 := by
  have hpos : 0 < d / Nat.gcd d s :=
    Nat.div_pos (Nat.gcd_le_left s hd) (Nat.gcd_pos_of_pos_left s hd)
  have hle : d ≤ d / Nat.gcd d s := Nat.le_of_dvd hpos h.2
  have heq : d / Nat.gcd d s = d :=
    le_antisymm (Nat.div_le_self d _) hle
  have hmul : Nat.gcd d s * (d / Nat.gcd d s) = d :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d s)
  rw [heq] at hmul
  have : Nat.gcd d s * d = 1 * d := by rw [hmul]; ring
  exact Nat.mul_right_cancel hd this

theorem crt_iff {A₁ A₂ L₁ L₂ : ℤ} :
    (∃ res : ℤ, res ≡ A₁ [ZMOD L₁] ∧ res ≡ A₂ [ZMOD L₂])
      ↔ A₁ ≡ A₂ [ZMOD (Int.gcd L₁ L₂ : ℤ)] := by
  constructor
  · rintro ⟨res, h1, h2⟩
    exact (Int.ModEq.of_dvd (Int.gcd_dvd_left L₁ L₂) h1.symm).trans
      (Int.ModEq.of_dvd (Int.gcd_dvd_right L₁ L₂) h2)
  · intro h
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
    refine ⟨A₁ + L₁ * (Int.gcdA L₁ L₂) * k, ?_, ?_⟩
    · rw [Int.modEq_iff_dvd]
      exact ⟨-(Int.gcdA L₁ L₂) * k, by ring⟩
    · rw [Int.modEq_iff_dvd]
      refine ⟨Int.gcdB L₁ L₂ * k, ?_⟩
      have hbez : (Int.gcd L₁ L₂ : ℤ)
          = L₁ * Int.gcdA L₁ L₂ + L₂ * Int.gcdB L₁ L₂ :=
        Int.gcd_eq_gcd_ab L₁ L₂
      have : A₂ - (A₁ + L₁ * Int.gcdA L₁ L₂ * k)
          = L₂ * (Int.gcdB L₁ L₂ * k) := by
        have hk' : A₂ - A₁ = (Int.gcd L₁ L₂ : ℤ) * k := hk
        rw [hbez] at hk'
        linear_combination hk'
      exact this

end CollatzConjecture.MarkedPeriodDescentCRT
