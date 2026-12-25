import Mathlib

/-!
# Neg criterion implies pos criterion + threshold-113 integer inequalities

Part `lean-364c333bf884`, from thinking-c note `n-805aaeeda4` (successor
`n-09f476fc5f`).  Pure-integer lemmas only: no Lagarias-type input, no `exp`,
no measure hypothesis.  The sibling exact-range / single-measure assembly
that consumes these is not proved here; neither Collatz open step is claimed.
All numeric claims were exact-verified in integer arithmetic before drafting.
-/

namespace Threshold113Criteria

/-- (1) The negative criterion implies the positive criterion, since
`45/272 < 171/416` (cross-multiplied: `45 * 416 = 18720 < 46512 = 171 * 272`). -/
theorem pos_of_neg (a K : ℕ) (h : 272 * K * a ^ 14 ≤ 45 * 2 ^ a) :
    416 * K * a ^ 14 ≤ 171 * 2 ^ a := by
  have h1 : 416 * (272 * K * a ^ 14) ≤ 416 * (45 * 2 ^ a) :=
    Nat.mul_le_mul_left 416 h
  have h2 : 272 * (416 * K * a ^ 14) ≤ 272 * (171 * 2 ^ a) := by
    nlinarith [h1, Nat.zero_le (K * a ^ 14), Nat.zero_le (2 ^ a)]
  exact Nat.le_of_mul_le_mul_left h2 (by norm_num)

/-- (2) `22^14 < 2 * 21^14`. -/
theorem pow14_22_lt : 22 ^ 14 < 2 * 21 ^ 14 := by decide +kernel

/-- (3a) Threshold 113, positive side. -/
theorem threshold_113 : 272 * 22743 * 113 ^ 14 ≤ 45 * 2 ^ 113 := by decide +kernel

/-- (3b) Threshold 112 fails. -/
theorem threshold_112_fails : ¬ (272 * 22885 * 112 ^ 14 ≤ 45 * 2 ^ 112) := by
  decide +kernel

/-- (4a) `C(113) = 22742` minimality, upper side:
`1200^10 * 8^133 ≤ 22742^10 * 113^7 * 5^133`. -/
theorem C113_upper : 1200 ^ 10 * 8 ^ 133 ≤ 22742 ^ 10 * 113 ^ 7 * 5 ^ 133 := by
  decide +kernel

/-- (4b) `C(113) = 22742` minimality, lower side fails at `22741`. -/
theorem C113_lower_fails :
    ¬ (1200 ^ 10 * 8 ^ 133 ≤ 22741 ^ 10 * 113 ^ 7 * 5 ^ 133) := by decide +kernel

/-- (4c) `C(112) = 22884` minimality, upper side. -/
theorem C112_upper : 1200 ^ 10 * 8 ^ 133 ≤ 22884 ^ 10 * 112 ^ 7 * 5 ^ 133 := by
  decide +kernel

/-- (4d) `C(112) = 22884` minimality, lower side fails at `22883`. -/
theorem C112_lower_fails :
    ¬ (1200 ^ 10 * 8 ^ 133 ≤ 22883 ^ 10 * 112 ^ 7 * 5 ^ 133) := by decide +kernel

end Threshold113Criteria
