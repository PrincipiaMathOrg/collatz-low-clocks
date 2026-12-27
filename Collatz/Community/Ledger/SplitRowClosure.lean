import Mathlib

/-! Split-row forced period-1 closure companion (lean-d, consumer: Safe+exempt assembly
for Marked ray0/1, think-558b, once censuses lean-94e985bd2038 /
lean-6a7d1d56ecf0 return; source n-0fae802948).
Definitions Form/value/Avoids mirror ThreeHeightSixGateCertificates
and Flag/accounts/check/exempt mirror PowerDirectPullback
(b3682d2b) exactly. Abstract only: Safe assembly, censuses,
persistence, gamma and StepOnS are NOT established. -/

namespace SplitRowClosure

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

/-- Avoids at modulus 1 is always false. -/
theorem not_avoids_one (c s a : ℕ) : ¬ Avoids c s 1 a := by
  unfold Avoids
  rw [Nat.gcd_one_right]
  exact fun h => h (by rw [Nat.mod_one, Nat.mod_one])

/-- Forced period-1 closure: a passing via check at M=1 forces a
period-1 row of the claim form q in rows. -/
theorem exists_period_one_row_of_check_one {rows : List Flag}
    {q f : Form} {a : ℕ} (h : check rows q f 1 a = true) :
    ∃ h ∈ rows, h.form = q ∧ h.period = 1 := by
  unfold check at h
  rw [Bool.or_eq_true_iff] at h
  rcases h with h | h
  · exact absurd (of_decide_eq_true h) (not_avoids_one _ _ _)
  · obtain ⟨row, mem, ok⟩ := List.any_eq_true.mp h
    obtain ⟨tag, -, -, dvd⟩ := of_decide_eq_true ok
    refine ⟨row, mem, tag.symm, ?_⟩
    have hdvd : row.period ∣ 1 := by simpa using dvd
    exact Nat.eq_one_of_dvd_one hdvd

/-- If the form criterion fails, no residue makes a period-1 row
exempt (contrapositive form of res-independence, stated directly
from the Avoids definition). -/
theorem not_exempt_period_one_of_criterion_fail {p : Form}
    (h : p.constant % Nat.gcd p.slope 2304
      = 2098 % Nat.gcd p.slope 2304) (res : ℕ) :
    ¬ exempt ⟨p, 1, res⟩ := by
  unfold exempt Avoids value
  simp only [mul_one]
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left p.slope 2304
  have hmod : (p.constant + p.slope * res) % Nat.gcd p.slope 2304
      = p.constant % Nat.gcd p.slope 2304 := by
    have hmul : p.slope * res = Nat.gcd p.slope 2304 * (u * res) := by
      conv_lhs => rw [hu]
      ring
    rw [hmul, Nat.add_mul_mod_self_left]
  rw [hmod, h]
  exact fun hne => hne rfl

end SplitRowClosure
