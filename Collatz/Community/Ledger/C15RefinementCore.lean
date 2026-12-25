import Collatz.Community.Ledger.C15eSubclassSplitCore

/- c15 refinement obstruction (lean-6ec782b281b4), staged
   core. Delta bounds, theta budget arithmetic, and the
   uniform-return iff interface. NOT established here: the
   diagonal avoider construction, endpoint descent on either
   arm, or Kept composition. Per the critic note, density
   alone does not settle every member. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.C15RefinementCore

/-- delta = 1 / (2^H * 3^r) lies in (0, 1]. -/
theorem delta_bounds (H r : ℕ) :
    0 < (1 : ℚ) / (2 ^ H * 3 ^ r) ∧
      (1 : ℚ) / (2 ^ H * 3 ^ r) ≤ 1 := by
  have hpos : (0 : ℚ) < 2 ^ H * 3 ^ r := by positivity
  constructor
  · positivity
  · rw [div_le_one hpos]
    have h1 : (1 : ℚ) ≤ 2 ^ H := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    calc (1 : ℚ) = 1 * 1 := by norm_num
      _ ≤ 2 ^ H * 3 ^ r :=
        mul_le_mul h1 h2 (by norm_num) (by positivity)

/-- Theta budget: splitting a budget theta into two arms each
    at most theta/2 keeps the total within theta. -/
theorem theta_budget {theta a b : ℚ} (ha : a ≤ theta / 2)
    (hb : b ≤ theta / 2) : a + b ≤ theta := by linarith

/-- Uniform return iff uniform theta-descent on both arms,
    as caller hypotheses in both directions. -/
theorem uniform_return_iff {ret descent₁ descent₂ : Prop}
    (hfwd : ret → descent₁ ∧ descent₂)
    (hbwd : descent₁ ∧ descent₂ → ret) :
    ret ↔ descent₁ ∧ descent₂ :=
  ⟨hfwd, hbwd⟩

end CollatzConjecture.C15RefinementCore
