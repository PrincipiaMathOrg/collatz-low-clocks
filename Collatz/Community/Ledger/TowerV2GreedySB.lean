import Mathlib
import Collatz.Community.Ledger.TowerV2Greedy

/-! Tower v2-greedy S_B corollary packaging (delegate
lean-e33e87d2bc04, lean-h PREP: submit only after
TowerV2Greedy.lean lands).

Abstract bridge: if two nondecreasing bounded exponent lists
have rational sums `ratSum = 4 * LHS` and equal
`S_B = 6 + 3^15 * (LHS - 1)`, then the lists are equal, by
`TowerV2Greedy.ratSum_injective`. The relations between
`ratSum`, `LHS` and `S_B` are explicit hypotheses; identifying
them with the census definitions remains the consumer's step.

Guards: census counts and tau/t determination in situ are
not proved here. -/

namespace TowerV2GreedySB

open TowerV2Greedy

theorem lhs_eq_of_sb_eq {L₁ L₂ : ℚ}
    (h : 6 + 3 ^ 15 * (L₁ - 1) = 6 + 3 ^ 15 * (L₂ - 1)) :
    L₁ = L₂ := by
  have hpos : (3 : ℚ) ^ 15 ≠ 0 := by norm_num
  have := mul_left_cancel₀ hpos (by linarith : 3 ^ 15 * (L₁ - 1) = 3 ^ 15 * (L₂ - 1))
  linarith

theorem list_eq_of_sb_eq {M : Nat} {l₁ l₂ : List Nat} {L₁ L₂ : ℚ}
    (h₁ : Nondec l₁) (h₂ : Nondec l₂)
    (hb₁ : ∀ t ∈ l₁, t ≤ M) (hb₂ : ∀ t ∈ l₂, t ≤ M)
    (hr₁ : ratSum l₁ = 4 * L₁) (hr₂ : ratSum l₂ = 4 * L₂)
    (hsb : 6 + 3 ^ 15 * (L₁ - 1) = 6 + 3 ^ 15 * (L₂ - 1)) :
    l₁ = l₂ := by
  apply ratSum_injective h₁ h₂ hb₁ hb₂
  rw [hr₁, hr₂, lhs_eq_of_sb_eq hsb]

end TowerV2GreedySB
