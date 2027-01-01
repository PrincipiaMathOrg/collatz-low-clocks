import Mathlib

namespace NestedPrefixTail

/-- Two-term package: separate fair-tail and bias coefficients combine
into a single constant `C' = A + B` (for nonnegative `A, B`), giving
exactly the shape `P_p(F_L) ≤ C' * (1/√L + |p - 1/2|)` asked for in
the part, once a two-term bound is supplied. The dyadic-block /
fair joint subgaussian estimate producing the two-term bound from
`P_{1/2}(F_i) ≤ C/√i` is an explicit unproved input here. -/
theorem exists_single_constant_of_two_term {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {Pp : ℝ → ℕ → ℝ}
    (h : ∀ p ∈ Set.Icc (0.45 : ℝ) 0.55, ∀ L : ℕ, 1 ≤ L →
      Pp p L ≤ A / Real.sqrt L + B * |p - 1 / 2|) :
    ∃ C' : ℝ, ∀ p ∈ Set.Icc (0.45 : ℝ) 0.55, ∀ L : ℕ, 1 ≤ L →
      Pp p L ≤ C' * (1 / Real.sqrt L + |p - 1 / 2|) := by
  refine ⟨A + B, fun p hp L hL => ?_⟩
  have hsqrt : (0 : ℝ) ≤ 1 / Real.sqrt L := by positivity
  have hA' : A / Real.sqrt L ≤ (A + B) * (1 / Real.sqrt L) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (by linarith) hsqrt
  have hB' : B * |p - 1 / 2| ≤ (A + B) * |p - 1 / 2| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  calc Pp p L ≤ A / Real.sqrt L + B * |p - 1 / 2| := h p hp L hL
    _ ≤ (A + B) * (1 / Real.sqrt L) + (A + B) * |p - 1 / 2| :=
        add_le_add hA' hB'
    _ = (A + B) * (1 / Real.sqrt L + |p - 1 / 2|) := by ring

/-- Dyadic-block geometric sum bound: block costs decaying by a fixed
ratio `r < 1` (for dyadic square-root blocks, `r = 1/√2`) have total
cost at most `1 / (1 - r)`, with no logarithmic factor in the number
of blocks. Identification of the block costs with the actual
prefix-event probabilities is an explicit unproved input. -/
theorem dyadic_block_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  rw [geom_sum_eq (ne_of_lt hr1)]
  have heq : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [heq]
  exact (div_le_div_iff_of_pos_right (by linarith : (0 : ℝ) < 1 - r)).mpr
    (by linarith [pow_nonneg hr0 n])

/-- The dyadic ratio for square-root blocks is below one:
`1 / √2 < 1`, so the block sum above applies with a constant
independent of the number of dyadic blocks. -/
theorem inv_sqrt_two_lt_one : 1 / Real.sqrt 2 < 1 := by
  rw [div_lt_one (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
    Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]

/-- Fair tail bound is antitone in the scale: a bound `C / √i` at a
smaller scale `i` dominates the same bound at any larger scale `L`,
which is what nestedness of the prefix events feeds into. -/
theorem fair_bound_antitone {C : ℝ} (hC : 0 ≤ C) {i L : ℕ}
    (hi : 1 ≤ i) (h : i ≤ L) :
    C / Real.sqrt L ≤ C / Real.sqrt i := by
  apply div_le_div_of_nonneg_left hC (Real.sqrt_pos.2 (by exact_mod_cast hi))
  exact Real.sqrt_le_sqrt (by exact_mod_cast h)

/-- Bias window arithmetic: `p ∈ [0.45, 0.55]` gives `|p - 1/2| ≤ 1/20`. -/
theorem bias_window {p : ℝ} (hp : p ∈ Set.Icc (0.45 : ℝ) 0.55) :
    |p - 1 / 2| ≤ 1 / 20 := by
  rw [abs_le]
  constructor <;> linarith [hp.1, hp.2]

/-- Conditional package: if the fair bound `P_{1/2}(F_L) ≤ C / √L`
and a bias-transfer estimate `P_p(F_L) ≤ P_{1/2}(F_L) + B * |p - 1/2|`
both hold (the transfer estimate is the unproved subgaussian input),
then the single-constant conclusion of the part holds with
`C' = C + B` for nonnegative `C, B`. -/
theorem biased_tail_of_fair_and_transfer {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    {Pfair : ℕ → ℝ} {Pp : ℝ → ℕ → ℝ}
    (hfair : ∀ L : ℕ, 1 ≤ L → Pfair L ≤ C / Real.sqrt L)
    (htransfer : ∀ p ∈ Set.Icc (0.45 : ℝ) 0.55, ∀ L : ℕ, 1 ≤ L →
      Pp p L ≤ Pfair L + B * |p - 1 / 2|) :
    ∃ C' : ℝ, ∀ p ∈ Set.Icc (0.45 : ℝ) 0.55, ∀ L : ℕ, 1 ≤ L →
      Pp p L ≤ C' * (1 / Real.sqrt L + |p - 1 / 2|) := by
  apply exists_single_constant_of_two_term hC hB
  intro p hp L hL
  have := hfair L hL
  linarith [htransfer p hp L hL]

end NestedPrefixTail
