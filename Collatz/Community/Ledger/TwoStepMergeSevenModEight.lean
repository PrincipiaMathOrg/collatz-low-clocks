import Collatz.Ledger.ShortcutBlockTransport

/-!
# Two-step merge `T²(3N-1) = T²(N-1)` for `N ≡ 7 mod 8`

`T = shortcutStep` (`x/2` for even `x`, `(3x+1)/2` for odd `x`). For `N % 8 = 7`:
`3N-1 ≡ 4 mod 8` halves twice to `(3N-1)/4`; `N-1 ≡ 6 mod 8` halves once to the odd
`(N-1)/2`, and then `(3(N-1)/2+1)/2 = (3N-1)/4`. Proposition 3 of note n-4faf9535e4.
-/

namespace CollatzConjecture
namespace TwoStepMergeSevenModEight

theorem two_steps_three_mul_sub_one (N : ℕ) (hN : N % 8 = 7) :
    shortcutStep (shortcutStep (3 * N - 1)) = (3 * N - 1) / 4 := by
  unfold shortcutStep
  split_ifs <;> simp only [Nat.even_iff] at * <;> omega

theorem two_steps_sub_one (N : ℕ) (hN : N % 8 = 7) :
    shortcutStep (shortcutStep (N - 1)) = (3 * N - 1) / 4 := by
  unfold shortcutStep
  split_ifs <;> simp only [Nat.even_iff] at * <;> omega

/-- `T^2(3N-1) = T^2(N-1)` for `N % 8 = 7`. -/
theorem two_step_merge (N : ℕ) (hN : N % 8 = 7) :
    shortcutStep (shortcutStep (3 * N - 1)) = shortcutStep (shortcutStep (N - 1)) := by
  rw [two_steps_three_mul_sub_one N hN, two_steps_sub_one N hN]

theorem two_step_merge_iterate (N : ℕ) (hN : N % 8 = 7) :
    shortcutStep^[2] (3 * N - 1) = shortcutStep^[2] (N - 1) := by
  exact two_step_merge N hN

end TwoStepMergeSevenModEight
end CollatzConjecture
