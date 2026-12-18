import Mathlib.Tactic

namespace BetaObstruction

theorem no_uniform (H : ℕ) : ∃ w, H < w := ⟨H + 1, Nat.lt_succ_self H⟩
theorem germ_form (y : ℕ) : 9 * y + 1 > 9 * y := by omega

end BetaObstruction
