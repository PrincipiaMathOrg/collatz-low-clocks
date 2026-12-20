import Mathlib

namespace CollatzConjecture.CycleIntegralityObstruction

/-- Abstract cycle equation for a Collatz cycle word with `k` odd steps
and `s` total halvings: root `x ≥ 1`, numerator `B > 0`,
`(2^s - 3^k) * x = B`. Each theorem excludes a class of words. -/
theorem denominator_pos {s k : ℕ} {x B : ℤ}
    (hx : 1 ≤ x) (hB : 0 < B)
    (h : ((2 : ℤ) ^ s - (3 : ℤ) ^ k) * x = B) :
    0 < (2 : ℤ) ^ s - (3 : ℤ) ^ k := by
  by_contra hle
  push_neg at hle
  have hmul : ((2 : ℤ) ^ s - (3 : ℤ) ^ k) * x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle (by omega)
  omega

theorem two_pow_gt_three_pow {s k : ℕ} {x B : ℤ}
    (hx : 1 ≤ x) (hB : 0 < B)
    (h : ((2 : ℤ) ^ s - (3 : ℤ) ^ k) * x = B) :
    (3 : ℤ) ^ k < (2 : ℤ) ^ s := by
  have hd := denominator_pos hx hB h
  linarith

theorem denominator_le_numerator {s k : ℕ} {x B : ℤ}
    (hx : 1 ≤ x) (hB : 0 < B)
    (h : ((2 : ℤ) ^ s - (3 : ℤ) ^ k) * x = B) :
    (2 : ℤ) ^ s - (3 : ℤ) ^ k ≤ B := by
  have hd := denominator_pos hx hB h
  nlinarith [h, hd, hx, mul_le_mul_of_nonneg_left hx (le_of_lt hd)]

theorem nontrivial_forces_double {s k : ℕ} {x B : ℤ}
    (hx : 2 ≤ x) (hB : 0 < B)
    (h : ((2 : ℤ) ^ s - (3 : ℤ) ^ k) * x = B) :
    2 * ((2 : ℤ) ^ s - (3 : ℤ) ^ k) ≤ B := by
  have hd := denominator_pos (by omega) hB h
  nlinarith [h, hd, hx, mul_le_mul_of_nonneg_left hx (le_of_lt hd)]

theorem no_root_of_numerator_lt_denominator {s k : ℕ} {x B : ℤ}
    (hx : 1 ≤ x) (hB : 0 < B)
    (hlt : B < (2 : ℤ) ^ s - (3 : ℤ) ^ k) :
    ((2 : ℤ) ^ s - (3 : ℤ) ^ k) * x ≠ B := by
  intro h
  have hle := denominator_le_numerator hx hB h
  omega

end CollatzConjecture.CycleIntegralityObstruction
