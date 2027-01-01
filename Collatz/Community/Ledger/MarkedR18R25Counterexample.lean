import Mathlib

namespace CollatzConjecture.MarkedR18R25Counterexample

/-- Merge counts at depths 18 and 25 (k16a family), as stated in the part.
The identification of these constants with the concrete Merge census is an
explicit hypothesis for consumers; the arithmetic below is unconditional. -/
def R18 : ℕ := 212402
def R25 : ℕ := 26003797

theorem counts : R18 = 212402 ∧ R25 = 26003797 := ⟨rfl, rfl⟩

/-- The uniform contraction `17 * R25 ≤ 13 * R18` is false for these counts:
it fails by a factor of about 160. -/
theorem contraction_fails : ¬ (17 * R25 ≤ 13 * R18) := by
  unfold R18 R25; norm_num

theorem contraction_gap : 13 * R18 < 17 * R25 := by
  unfold R18 R25; norm_num

/-- Exact growth bracket over the seven depth levels 18 → 25. -/
theorem growth_bracket : 122 * R18 < R25 ∧ R25 < 123 * R18 := by
  unfold R18 R25; constructor <;> norm_num

theorem growth_amount : R25 - R18 = 25791395 := rfl

/-- Retained-ticket price impossibility: at any positive per-ticket price,
the depth-25 retained total exceeds the depth-18 total, so no pricing with
a uniform positive ticket price can make depth ≤ 25 retained tickets fit
inside the depth-18 budget scaled by `13/17`. -/
theorem price_impossible {p : ℚ} (hp : 0 < p) :
    ¬ ((R25 : ℚ) * p ≤ (13 / 17) * (R18 : ℚ) * p) := by
  unfold R18 R25
  norm_num
  linarith [hp]

theorem price_exceeds {p : ℚ} (hp : 0 < p) :
    (R18 : ℚ) * p < (R25 : ℚ) * p := by
  unfold R18 R25
  norm_num
  linarith [hp]

/-- Any budget that funds the depth-25 retained tickets at price `p`
must exceed 122 times the depth-18 retained total at the same price. -/
theorem budget_lower_bound {p B : ℚ} (hp : 0 < p) (hB : (R25 : ℚ) * p ≤ B) :
    122 * ((R18 : ℚ) * p) < B := by
  have h : (122 : ℚ) * R18 < R25 := by unfold R18 R25; norm_num
  have := mul_lt_mul_of_pos_right h hp
  calc 122 * ((R18 : ℚ) * p) = (122 * R18) * p := by ring
    _ < (R25 : ℚ) * p := this
    _ ≤ B := hB

end CollatzConjecture.MarkedR18R25Counterexample
