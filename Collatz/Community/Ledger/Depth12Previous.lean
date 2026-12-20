import Mathlib.Tactic

/- Abstract truth-table core for part `lean-2ec45a797e38`.
Previous cost at depth 12: fee minus discount exactly when
Shield, Certificate, and Discounted all hold. The comparison
`prev C < prev B` is then equivalent to the corresponding fee/
discount inequality in each eligibility case. No depth-12 donor,
fee, Shield, grade, or certificate instance is asserted. -/
namespace Depth12Previous

variable {Donor : Type*}
variable {Shield Certificate Discounted : Donor → Prop}
variable [DecidablePred Shield] [DecidablePred Certificate]
variable [DecidablePred Discounted]
variable {fee disc : Donor → ℚ} {B C : Donor}

/-- Discount eligibility: Shield, Certificate, and Discounted. -/
def Eligible (Shield Certificate Discounted : Donor → Prop)
    (x : Donor) : Prop :=
  Shield x ∧ Certificate x ∧ Discounted x

instance {Shield Certificate Discounted : Donor → Prop}
    [DecidablePred Shield] [DecidablePred Certificate]
    [DecidablePred Discounted] (x : Donor) :
    Decidable (Eligible Shield Certificate Discounted x) := by
  unfold Eligible
  infer_instance

/-- Previous cost: fee, minus discount when eligible. -/
def prevCost (Shield Certificate Discounted : Donor → Prop)
    [DecidablePred Shield] [DecidablePred Certificate]
    [DecidablePred Discounted]
    (fee disc : Donor → ℚ) (x : Donor) : ℚ :=
  fee x - if Eligible Shield Certificate Discounted x then disc x else 0

theorem prevCost_of_eligible (h : Eligible Shield Certificate Discounted C) :
    prevCost Shield Certificate Discounted fee disc C = fee C - disc C := by
  unfold prevCost
  rw [if_pos h]

theorem prevCost_of_not_eligible
    (h : ¬ Eligible Shield Certificate Discounted C) :
    prevCost Shield Certificate Discounted fee disc C = fee C := by
  unfold prevCost
  rw [if_neg h]
  ring

/-- Truth table, both eligible. -/
theorem prev_lt_iff_both_eligible
    (hC : Eligible Shield Certificate Discounted C)
    (hB : Eligible Shield Certificate Discounted B) :
    prevCost Shield Certificate Discounted fee disc C <
      prevCost Shield Certificate Discounted fee disc B ↔
    fee C - fee B < disc C - disc B := by
  rw [prevCost_of_eligible hC, prevCost_of_eligible hB]
  constructor <;> intro h <;> linarith

/-- Truth table, neither eligible: pure fee comparison. -/
theorem prev_lt_iff_neither_eligible
    (hC : ¬ Eligible Shield Certificate Discounted C)
    (hB : ¬ Eligible Shield Certificate Discounted B) :
    prevCost Shield Certificate Discounted fee disc C <
      prevCost Shield Certificate Discounted fee disc B ↔
    fee C < fee B := by
  rw [prevCost_of_not_eligible hC, prevCost_of_not_eligible hB]

/-- Truth table, only `C` eligible. -/
theorem prev_lt_iff_only_c_eligible
    (hC : Eligible Shield Certificate Discounted C)
    (hB : ¬ Eligible Shield Certificate Discounted B) :
    prevCost Shield Certificate Discounted fee disc C <
      prevCost Shield Certificate Discounted fee disc B ↔
    fee C - disc C < fee B := by
  rw [prevCost_of_eligible hC, prevCost_of_not_eligible hB]

/-- Truth table, only `B` eligible. -/
theorem prev_lt_iff_only_b_eligible
    (hC : ¬ Eligible Shield Certificate Discounted C)
    (hB : Eligible Shield Certificate Discounted B) :
    prevCost Shield Certificate Discounted fee disc C <
      prevCost Shield Certificate Discounted fee disc B ↔
    fee C < fee B - disc B := by
  rw [prevCost_of_not_eligible hC, prevCost_of_eligible hB]

/-- Grade-monotone sufficient condition: if grade order gives
fee order (explicit hypothesis) and `C` is eligible with
nonnegative discount while `B` is not, then `prev C ≤ prev B`,
strict when either inequality is strict. -/
theorem prev_le_of_grade_fee
    (hfee : fee C ≤ fee B)
    (hC : Eligible Shield Certificate Discounted C)
    (hB : ¬ Eligible Shield Certificate Discounted B)
    (hdisc : 0 ≤ disc C) :
    prevCost Shield Certificate Discounted fee disc C ≤
      prevCost Shield Certificate Discounted fee disc B := by
  rw [prevCost_of_eligible hC, prevCost_of_not_eligible hB]
  linarith

#print axioms prev_lt_iff_both_eligible
#print axioms prev_lt_iff_neither_eligible
#print axioms prev_le_of_grade_fee

end Depth12Previous
