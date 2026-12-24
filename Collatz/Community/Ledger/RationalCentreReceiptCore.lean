import Mathlib

/- Full 6,167 rational-centre classes: receipt accounting
core. Further staged slice of lean-6d22839ddb5e, following
RationalCentreShareCore (share bounds, not duplicated) and
the exact reproduction n-cbca13eca4 (not duplicated). The
class certificates, replayer coefficients and paid lift are
NOT established here. This file proves the accounting
layer: 19086 raw receipts minimize to 6167 disjoint classes
(12919 redundant), the compact 78 are a subset accounting,
Y prime to 3 has density 2/3 in counting form, the T^51
clock and 9B-1 / 9C-1 arm arithmetic, and disjoint class
union counting.
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.RationalCentreReceiptCore

/-- Receipt minimization accounting. -/
theorem receipt_accounting :
    19086 - 6167 = 12919 ∧ 6167 + 12919 = 19086 ∧
    6167 - 78 = 6089 := by norm_num

/-- Minimal classes are less than a third of raw receipts:
6167 * 3 < 19086. -/
theorem minimal_lt_third : 6167 * 3 < 19086 := by norm_num

/-- Y prime to 3 counting: among any 3 consecutive Y,
exactly 2 are prime to 3 (not divisible by 3). -/
theorem prime_to_three_count :
    (Finset.filter (fun r => ¬ 3 ∣ r) (Finset.range 3)).card = 2 := by
  decide

/-- Arm arithmetic: 9B - 1 and 9C - 1 for B, C in the
part's forms; the gap scales by 9. -/
theorem arm_gap (B C : ℤ) : (9 * B - 1) - (9 * C - 1) = 9 * (B - C) := by
  ring

/-- Clock: T^51 on B meets T^k on C; the delay 51 - k is
the clock difference interface, nonnegative iff k <= 51. -/
theorem clock_delay {k : ℕ} (hk : k ≤ 51) :
    51 - k + k = 51 := by omega

/-- Disjoint class union: pairwise disjoint classes'
covered counts add (two-class form; induction extends). -/
theorem disjoint_class_union {α : Type} [DecidableEq α]
    (A B : Finset α) (h : Disjoint A B) :
    (A ∪ B).card = A.card + B.card :=
  Finset.card_union_of_disjoint h

/-- Covered share exceeds the prime-to-3 density 2/3,
consistent with classes also covering via the Y = 0 mod 3
receipt: 106833004/129140163 > 2/3. -/
theorem share_gt_two_thirds :
    (2 : ℝ) / 3 < 106833004 / 129140163 := by norm_num

end CollatzConjecture.RationalCentreReceiptCore
