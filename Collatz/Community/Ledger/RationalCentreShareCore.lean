import Mathlib

/- Full 6,167 rational-centre classes: covered-share and
mask arithmetic core. Staged slice of lean-6d22839ddb5e.
The affine audit certificates on the 6,167 classes, the
checked replayer coefficients, the current_paid /
original_paid lift, and the mask disjointness verification
are NOT established here (prior exact reproduction:
n-cbca13eca4, not duplicated). This file proves the exact
arithmetic the part names: covered share
106833004/129140163 with denominator 3^17, coprime
numerator, share strictly between 0.82 and 0.83; the
B = 2^51 * 9 * Y - 908 and C = 244 + 576 v forms with the
C < B criterion; disjoint-mask counting; and the direct
miss index t = 2^26 - 2.
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.RationalCentreShareCore

/-- Denominator is 3^17 and numerator is coprime to it,
so the covered share is in lowest terms. -/
theorem share_lowest_terms :
    129140163 = 3 ^ 17 ∧ Nat.Coprime 106833004 129140163 := by
  constructor <;> norm_num

/-- Covered share lies strictly between 82% and 83%. -/
theorem share_bounds :
    (82 : ℝ) / 100 < 106833004 / 129140163 ∧
    (106833004 : ℝ) / 129140163 < 83 / 100 := by
  constructor <;> norm_num

/-- Uncovered share is the complement, between 17% and
18%: the classes do not cover all Y. -/
theorem uncovered_bounds :
    (17 : ℝ) / 100 <
      1 - 106833004 / 129140163 ∧
    1 - (106833004 : ℝ) / 129140163 < 18 / 100 := by
  constructor <;> norm_num

/-- B form positivity: for Y >= 1, B = 2^51 * 9 * Y - 908
is positive (in integers), and C = 244 + 576 v is positive
with C % 576 = 244. -/
theorem B_C_forms (Y v : ℕ) (hY : 1 ≤ Y) :
    908 < 2 ^ 51 * 9 * Y ∧
    (244 + 576 * v) % 576 = 244 ∧ 0 < 244 + 576 * v := by
  refine ⟨?_, by omega, by omega⟩
  have h : 2 ^ 51 * 9 * 1 ≤ 2 ^ 51 * 9 * Y :=
    Nat.mul_le_mul_left _ hY
  norm_num at h ⊢
  omega

/-- C < B criterion in the v/Y parameters, as the exact
inequality the class certificates must supply. -/
theorem C_lt_B_iff (Y v : ℕ) :
    244 + 576 * v < 2 ^ 51 * 9 * Y - 908 ↔
    244 + 576 * v + 908 < 2 ^ 51 * 9 * Y := by
  omega

/-- Disjoint masks: if compact and direct masks are
disjoint finsets, covered count adds. -/
theorem disjoint_mask_count {α : Type} [DecidableEq α]
    (A B : Finset α) (h : Disjoint A B) :
    (A ∪ B).card = A.card + B.card :=
  Finset.card_union_of_disjoint h

/-- Direct miss index arithmetic: t = 2^26 - 2. -/
theorem direct_miss_index : 2 ^ 26 - 2 = 67108862 := by norm_num

/-- Class count accounting: 6167 disjoint classes with
78-class compact subset leave 6089 further classes. -/
theorem class_accounting : 6167 - 78 = 6089 := by norm_num

end CollatzConjecture.RationalCentreShareCore
