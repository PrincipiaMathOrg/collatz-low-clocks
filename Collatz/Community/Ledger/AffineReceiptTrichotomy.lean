import Mathlib.Tactic

namespace CollatzConjecture.AffineReceiptTrichotomy

/-- Slope-heavy helper: if the affine receipt `a * t + b` (with `a ≥ 1`)
    stays within budget `B`, then the parameter `t` is bounded by `B - b`.
    Hence it pays only a finite initial segment. -/
theorem finite_initial_segment {a b B t : ℤ} (ha : 1 ≤ a)
    (ht : 0 ≤ t) (h : a * t + b ≤ B) : t ≤ B - b := by
  nlinarith [mul_le_mul_of_nonneg_right ha ht]

/-- Trichotomy, positive slope case: the paying set is bounded above. -/
theorem bounded_of_pos_slope {a b B : ℤ} (ha : 0 < a) :
    ∃ N : ℤ, ∀ t : ℤ, 0 ≤ t → a * t + b ≤ B → t ≤ N := by
  refine ⟨B - b, fun t ht h => ?_⟩
  have ha1 : 1 ≤ a := ha
  exact finite_initial_segment ha1 ht h

/-- Trichotomy, zero slope case: receipt is constant; either every
    parameter pays or none does. -/
theorem zero_slope {b B : ℤ} :
    (∀ t : ℤ, 0 * t + b ≤ B) ∨ (∀ t : ℤ, ¬ 0 * t + b ≤ B) := by
  by_cases h : b ≤ B
  · exact Or.inl (fun t => by simpa using h)
  · exact Or.inr (fun t => by simpa using h)

/-- Trichotomy, negative slope case: the paying set is cofinite —
    beyond an explicit threshold every parameter pays. -/
theorem cofinite_of_neg_slope {a b B : ℤ} (ha : a ≤ -1) :
    ∃ N : ℤ, ∀ t : ℤ, N ≤ t → a * t + b ≤ B := by
  refine ⟨|b - B|, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (abs_nonneg _) ht
  have ht1 : b - B ≤ t := le_trans (le_abs_self _) ht
  nlinarith [mul_le_mul_of_nonneg_right ha ht0]

/-- Full trichotomy statement. -/
theorem trichotomy (a b B : ℤ) :
    (0 < a ∧ ∃ N : ℤ, ∀ t : ℤ, 0 ≤ t → a * t + b ≤ B → t ≤ N) ∨
    (a = 0 ∧ ((∀ t : ℤ, a * t + b ≤ B) ∨ (∀ t : ℤ, ¬ a * t + b ≤ B))) ∨
    (a < 0 ∧ ∃ N : ℤ, ∀ t : ℤ, N ≤ t → a * t + b ≤ B) := by
  rcases lt_trichotomy a 0 with h | h | h
  · exact Or.inr (Or.inr ⟨h, cofinite_of_neg_slope (by omega)⟩)
  · subst h
    exact Or.inr (Or.inl ⟨rfl, zero_slope⟩)
  · exact Or.inl ⟨h, bounded_of_pos_slope h⟩

end CollatzConjecture.AffineReceiptTrichotomy
