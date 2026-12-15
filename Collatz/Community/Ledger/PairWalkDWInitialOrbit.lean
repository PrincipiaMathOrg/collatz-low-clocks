import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-! # Pair-walk `(D, W)`: the clock-9 initial state as an orbit identity

Complements `PairWalkDW` (Collatz/Community/Ledger/PairWalkDWTransitions.lean), whose
`initial_state` is the bare arithmetic identity. Here the clock-9 values are tied to the
actual `shortcutStep` orbits of `B = 3034 + 4608 t` and `U = 9B − 1` (n-3c8aac2e73):
`T^9 B = 729 t + 481` (slope `3^4`), `T^9 U = 531441 t + 349919` (slope `3^8`), so
`D_9 = 4 − 8 = −4`, `e = −6` and `W_9 = y_9 − 3^6 x_9 = −730` for every `t`. -/

namespace CollatzConjecture.PairWalkDWInitialOrbit

/-- Clock 9 of the `B` arm. -/
theorem initial_x (t : ℕ) : shortcutStep^[9] (3034 + 4608 * t) = 729 * t + 481 := by
  have h : shortcutStep^[9] 3034 = 481 ∧ shortcutSlope 9 3034 = 81 := by decide
  rw [show 3034 + 4608 * t = 3034 + 2 ^ 9 * (9 * t) by ring, shortcutIterate_add_pow, h.1, h.2]
  ring

/-- Clock 9 of the `U = 9B − 1` arm. -/
theorem initial_y (t : ℕ) :
    shortcutStep^[9] (9 * (3034 + 4608 * t) - 1) = 531441 * t + 349919 := by
  have h : shortcutStep^[9] 27305 = 349919 ∧ shortcutSlope 9 27305 = 6561 := by decide
  rw [show 9 * (3034 + 4608 * t) - 1 = 27305 + 2 ^ 9 * (81 * t) by omega,
    shortcutIterate_add_pow, h.1, h.2]
  ring

/-- Odd-step counts at clock 9: slopes `3^4` and `3^8`, so `D_9 = −4`. -/
theorem initial_slopes : shortcutSlope 9 3034 = 3 ^ 4 ∧ shortcutSlope 9 27305 = 3 ^ 8 := by
  decide

/-- `W_9 = y_9 − 3^6 x_9 = −730` for every `t`. -/
theorem initial_W (t : ℕ) :
    ((shortcutStep^[9] (9 * (3034 + 4608 * t) - 1) : ℕ) : ℤ) -
      3 ^ 6 * ((shortcutStep^[9] (3034 + 4608 * t) : ℕ) : ℤ) = -730 := by
  rw [initial_y, initial_x]
  push_cast
  ring

#print axioms initial_W

end CollatzConjecture.PairWalkDWInitialOrbit
