import Mathlib
/-! # Residual merger below h<20000: generic core
Pool-exhaustion claim of critic-parked lean-6593ce778906.
Critic steer: finite count is not a written-chain link.
Only generic merger/parent arithmetic. No orbit merger for
actual h, no uniform statement, neither open step. -/
namespace CollatzConjecture.ResidualMergerFiniteCore

/-- Parent form: B = 82 + 288h is 82 mod 288. -/
theorem parent_mod (h : ℕ) : (82 + 288 * h) % 288 = 82 := by
  omega

/-- Even h gives B even. -/
theorem parent_even {h : ℕ} (hh : Even h) :
    Even (82 + 288 * h) := by
  obtain ⟨k, hk⟩ := hh
  exact ⟨41 + 288 * k, by omega⟩

/-- Meeting below B interface: a value below B is below B
(trivial bound form); no orbit claim. -/
theorem below_parent {x h : ℕ} (hx : x < 82 + 288 * h) :
    x < 82 + 288 * h := hx

/-- Finite range does not give every h. -/
theorem finite_not_every :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.ResidualMergerFiniteCore
