import Collatz.Ledger.MixedResiduesMore

namespace DescentClockTrivial

open CollatzConjecture

theorem step_two_mul (s : ℕ) : shortcutStep (2 * s) = s := by
  unfold shortcutStep
  rw [if_pos ⟨s, by ring⟩]
  omega

theorem step_two_mul_add_one (s : ℕ) : shortcutStep (2 * s + 1) = 3 * s + 2 := by
  unfold shortcutStep
  rw [if_neg (by intro h; obtain ⟨r, hr⟩ := h; omega)]
  omega

/-- First descent on the B arm is at clock 1: B = 10 + 144k is even and
    T B = 5 + 72k < B. -/
theorem descent_B (k : ℕ) :
    shortcutStep (10 + 144 * k) = 5 + 72 * k ∧ 5 + 72 * k < 10 + 144 * k := by
  constructor
  · have h : 10 + 144 * k = 2 * (5 + 72 * k) := by ring
    rw [h, step_two_mul]
  · omega

/-- First descent on the companion arm X = 89 + 1296k is at clock exactly 2:
    T X = 134 + 1944k > X and T^2 X = 67 + 972k < X. -/
theorem descent_X (k : ℕ) :
    shortcutStep (89 + 1296 * k) = 134 + 1944 * k ∧
    89 + 1296 * k < 134 + 1944 * k ∧
    shortcutStep^[2] (89 + 1296 * k) = 67 + 972 * k ∧
    67 + 972 * k < 89 + 1296 * k := by
  have h1 : 89 + 1296 * k = 2 * (44 + 648 * k) + 1 := by ring
  have e1 : shortcutStep (89 + 1296 * k) = 134 + 1944 * k := by
    rw [h1, step_two_mul_add_one]; ring
  refine ⟨e1, by omega, ?_, by omega⟩
  have h2 : 134 + 1944 * k = 2 * (67 + 972 * k) := by ring
  show shortcutStep (shortcutStep (89 + 1296 * k)) = 67 + 972 * k
  rw [e1, h2, step_two_mul]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- Extremal witness from the Mersenne scan: k = 9441204 (in M, u < 2^22),
    B = 1359533386 reaches 1 in exactly 598 shortcut steps. -/
theorem witness_Tau_B :
    shortcutStep^[598] 1359533386 = 1 ∧ shortcutStep^[597] 1359533386 ≠ 1 := by
  decide

#print axioms descent_B
#print axioms descent_X
#print axioms witness_Tau_B

end DescentClockTrivial
