import Mathlib

namespace PascalMixedPole

/-- Original slope row: `O = 2098 + 2304 * V`, with `2098 = 2 * 1049`
and `2304 = 48^2`. -/
theorem slope_row (V : ℕ) :
    2098 + 2304 * V = 2 * (1049 + 1152 * V) ∧ 2304 = 48 ^ 2 := by
  constructor <;> ring

/-- Geometric level-cost summability form: costs bounded by
`C * r^p` with `0 ≤ r < 1` are summable. Identification of the
level costs with the actual mixed-pole Haar expectation is an
explicit unproved input. -/
theorem level_cost_summable {C r : ℝ} {cost : ℕ → ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcost : ∀ p, ‖cost p‖ ≤ C * r ^ p) :
    Summable cost := by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun p => norm_nonneg _) hcost
    (Summable.mul_left C (summable_geometric_of_lt_one hr0 hr1))

/-- Finite-lines form: a finite set of possible donor lines has a
bounding count. -/
theorem finite_lines_bound {S : Finset ℕ} :
    ∃ N, ∀ x ∈ S, x ≤ N :=
  ⟨S.sum id, fun x hx => Finset.single_le_sum (fun i _ => Nat.zero_le i) hx⟩

/-- Dimension bound form: `0.950 = 19 / 20 < 1`. -/
theorem dimension_bound : (19 : ℚ) / 20 < 1 ∧ (19 : ℚ) / 20 = 950 / 1000 := by
  norm_num

/-- Pascal sign form: alternating binomial signs cancel in pairs,
`(-1)^p + (-1)^(p+1) = 0` over ℚ. -/
theorem pascal_sign_cancel (p : ℕ) :
    (-1 : ℚ) ^ p + (-1 : ℚ) ^ (p + 1) = 0 := by
  rw [pow_succ]
  ring

/-- Conditional package: summability plus dimension bound. -/
theorem localization_package {C r : ℝ} {cost : ℕ → ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcost : ∀ p, ‖cost p‖ ≤ C * r ^ p) :
    Summable cost ∧ (19 : ℚ) / 20 < 1 :=
  ⟨level_cost_summable hr0 hr1 hcost, dimension_bound.1⟩

end PascalMixedPole
