import Mathlib

/-!
# Two-sided bounds for the period error of a cycle (n-513d7060ef, closing estimate)

For a positive cycle with odd inputs `x_i` (`i ∈ s`, `K = #s`) the period error is
`Δ = S - K log₂ 3 = ∑ log₂ (1 + 1/(3 x_i))`. This file proves, for any finite family of positive
reals, the two-sided framework

  `K / ((3 X + 1) ln 2) ≤ ∑ log₂ (1 + 1/(3 x_i)) ≤ K / (3 m ln 2)`  when `m ≤ x_i ≤ X`,

and its consequence for weakly convex cycles: Rossi's bound `K Δ ≤ c` forces
`K² ≤ c · ln 2 · (3 X + 1)`. With `c = (4 ln 2 / 3) 2^{5/K}` this is
`x_max ≥ K² / (4 (ln 2)² 2^{5/K}) - 1/3`, the inequality the referee found to be the *only*
consequence of (1) and the harmonic identity: it is a lower bound for the cycle maximum and
gives no contradiction by itself.
-/

namespace WeaklyConvexPeriodError

open Real Finset

/-- One-term lower bound: `log₂ (1 + 1/(3x)) ≥ 1 / ((3x+1) ln 2)`. -/
lemma term_lower {x : ℝ} (hx : 0 < x) :
    1 / ((3 * x + 1) * log 2) ≤ logb 2 (1 + 1 / (3 * x)) := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have key := one_sub_inv_le_log_of_pos (show 0 < 1 + 1 / (3 * x) by positivity)
  have e : 1 - (1 + 1 / (3 * x))⁻¹ = 1 / (3 * x + 1) := by field_simp; ring
  rw [e] at key
  rw [logb, ← div_div]
  exact (div_le_div_iff_of_pos_right hl2).2 key

/-- One-term upper bound: `log₂ (1 + 1/(3x)) ≤ 1 / (3x ln 2)`. -/
lemma term_upper {x : ℝ} (hx : 0 < x) :
    logb 2 (1 + 1 / (3 * x)) ≤ 1 / (3 * x * log 2) := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have key := log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * x) by positivity)
  have e : 1 / (3 * x * log 2) = 1 / (3 * x) / log 2 := by rw [div_div]
  rw [logb, e]
  exact (div_le_div_iff_of_pos_right hl2).2 (by linarith)

/-- Lower half: for positive reals `x_i ≤ X`, `#s / ((3X+1) ln 2) ≤ ∑ log₂ (1 + 1/(3 x_i))`. -/
theorem sum_lower {ι : Type*} (s : Finset ι) (x : ι → ℝ) {X : ℝ}
    (hx : ∀ i ∈ s, 0 < x i ∧ x i ≤ X) :
    (s.card : ℝ) / ((3 * X + 1) * log 2) ≤ ∑ i ∈ s, logb 2 (1 + 1 / (3 * x i)) := by
  rw [show (s.card : ℝ) / ((3 * X + 1) * log 2) = s.card • (1 / ((3 * X + 1) * log 2)) by
    rw [nsmul_eq_mul]; ring]
  apply Finset.card_nsmul_le_sum
  intro i hi
  obtain ⟨h1, h2⟩ := hx i hi
  refine le_trans ?_ (term_lower h1)
  apply one_div_le_one_div_of_le (by have := log_pos (by norm_num : (1:ℝ) < 2); positivity)
  have := log_pos (by norm_num : (1:ℝ) < 2)
  nlinarith

/-- Upper half: for reals `x_i ≥ m > 0`, `∑ log₂ (1 + 1/(3 x_i)) ≤ #s / (3 m ln 2)`. -/
theorem sum_upper {ι : Type*} (s : Finset ι) (x : ι → ℝ) {m : ℝ} (hm : 0 < m)
    (hx : ∀ i ∈ s, m ≤ x i) :
    ∑ i ∈ s, logb 2 (1 + 1 / (3 * x i)) ≤ (s.card : ℝ) / (3 * m * log 2) := by
  rw [show (s.card : ℝ) / (3 * m * log 2) = s.card • (1 / (3 * m * log 2)) by
    rw [nsmul_eq_mul]; ring]
  apply Finset.sum_le_card_nsmul
  intro i hi
  have h1 := hx i hi
  have hxi : 0 < x i := lt_of_lt_of_le hm h1
  refine le_trans (term_upper hxi) ?_
  have := log_pos (by norm_num : (1:ℝ) < 2)
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- **Two-sided period-error bounds.** For reals `0 < m ≤ x_i ≤ X` (`i ∈ s`),
`#s / ((3X+1) ln 2) ≤ ∑ log₂ (1 + 1/(3 x_i)) ≤ #s / (3 m ln 2)`. -/
theorem period_error_bounds {ι : Type*} (s : Finset ι) (x : ι → ℝ) {m X : ℝ} (hm : 0 < m)
    (hx : ∀ i ∈ s, m ≤ x i ∧ x i ≤ X) :
    (s.card : ℝ) / ((3 * X + 1) * log 2) ≤ ∑ i ∈ s, logb 2 (1 + 1 / (3 * x i)) ∧
      ∑ i ∈ s, logb 2 (1 + 1 / (3 * x i)) ≤ (s.card : ℝ) / (3 * m * log 2) :=
  ⟨sum_lower s x fun i hi => ⟨lt_of_lt_of_le hm (hx i hi).1, (hx i hi).2⟩,
    sum_upper s x hm fun i hi => (hx i hi).1⟩

/-- **What `K Δ ≤ c` gives.** If the cycle inputs satisfy `0 < x_i ≤ X` and
`K · ∑ log₂ (1 + 1/(3 x_i)) ≤ c` (`K = #s`), then `K² ≤ c · ln 2 · (3X + 1)`. -/
theorem card_sq_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) {X c : ℝ} (hX : 0 ≤ X)
    (hx : ∀ i ∈ s, 0 < x i ∧ x i ≤ X)
    (hΔ : (s.card : ℝ) * ∑ i ∈ s, logb 2 (1 + 1 / (3 * x i)) ≤ c) :
    (s.card : ℝ) ^ 2 ≤ c * log 2 * (3 * X + 1) := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hpos : 0 < (3 * X + 1) * log 2 := by positivity
  have hlow := sum_lower s x hx
  rw [div_le_iff₀ hpos] at hlow
  have hK : (0 : ℝ) ≤ s.card := by positivity
  calc (s.card : ℝ) ^ 2 = s.card * s.card := by ring
    _ ≤ s.card * ((∑ i ∈ s, logb 2 (1 + 1 / (3 * x i))) * ((3 * X + 1) * log 2)) :=
        mul_le_mul_of_nonneg_left hlow hK
    _ = (s.card * ∑ i ∈ s, logb 2 (1 + 1 / (3 * x i))) * ((3 * X + 1) * log 2) := by ring
    _ ≤ c * ((3 * X + 1) * log 2) := mul_le_mul_of_nonneg_right hΔ hpos.le
    _ = c * log 2 * (3 * X + 1) := by ring

/-- **Rossi's constant.** If `K Δ ≤ (4 ln 2 / 3) 2^{5/K}` then
`3 x_max + 1 ≥ 3 K² / (4 (ln 2)² 2^{5/K})`, i.e. `x_max ≥ K²/(4 (ln 2)² 2^{5/K}) - 1/3`. -/
theorem xmax_lower {ι : Type*} (s : Finset ι) (x : ι → ℝ) {X : ℝ} (hX : 0 ≤ X)
    (hx : ∀ i ∈ s, 0 < x i ∧ x i ≤ X)
    (hΔ : (s.card : ℝ) * ∑ i ∈ s, logb 2 (1 + 1 / (3 * x i)) ≤
      4 * log 2 / 3 * (2 : ℝ) ^ ((5 : ℝ) / s.card)) :
    3 * (s.card : ℝ) ^ 2 / (4 * log 2 ^ 2 * (2 : ℝ) ^ ((5 : ℝ) / s.card)) ≤ 3 * X + 1 := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have h := card_sq_le s x hX hx hΔ
  have hp : 0 < (2 : ℝ) ^ ((5 : ℝ) / s.card) := by positivity
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end WeaklyConvexPeriodError
