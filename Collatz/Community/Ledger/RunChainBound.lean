import Mathlib

/-!
# Chaining odd runs: `K ≤ (δ^m - 1)/(δ - 1) · log₂(a₀ + 1)` (n-8b5095fe8f, (U′))

`δ = log₂ 3`. Let `a_j ≥ 1` (run starts) and `k_j` (run lengths) satisfy, for `j < m`,
`2^{k_j} ≤ a_j + 1` (OddRunExact.start_ge) and `2 a_{j+1} < (a_j + 1)^δ`
(HercherRunStep.run_step). Then `∑_{j<m} k_j ≤ (δ^m - 1)/(δ - 1) · log₂(a_0 + 1)`.
-/

namespace CollatzConjecture.RunChainBound

open Real Finset

/-- From `2 a' < X` and `X ≥ 2`: `a' + 1 ≤ X`. -/
theorem succ_le {a' : ℕ} {X : ℝ} (h : 2 * (a' : ℝ) < X) (hX : 2 ≤ X) : (a' : ℝ) + 1 ≤ X := by
  linarith

theorem rpow_ge_two {a : ℕ} (ha : 1 ≤ a) : (2 : ℝ) ≤ ((a : ℝ) + 1) ^ Real.logb 2 3 := by
  have h1 : (2 : ℝ) ≤ (a : ℝ) + 1 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hδ : 1 ≤ Real.logb 2 3 := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
  calc (2 : ℝ) ≤ (a : ℝ) + 1 := h1
    _ = ((a : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ ((a : ℝ) + 1) ^ Real.logb 2 3 := Real.rpow_le_rpow_of_exponent_le (by linarith) hδ

/-- Geometric domination: `L (j+1) ≤ δ L j`, `L 0 ≥ 0`, `δ > 1` give
`∑_{j<m} L j ≤ (δ^m - 1)/(δ - 1) · L 0`. -/
theorem geom_bound (L : ℕ → ℝ) {δ : ℝ} (hδ : 1 < δ) (h0 : 0 ≤ L 0)
    (h : ∀ j, L (j + 1) ≤ δ * L j) (m : ℕ) :
    ∑ j ∈ range m, L j ≤ (δ ^ m - 1) / (δ - 1) * L 0 := by
  have pt : ∀ j, L j ≤ δ ^ j * L 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc L (j + 1) ≤ δ * L j := h j
        _ ≤ δ * (δ ^ j * L 0) := by gcongr
        _ = δ ^ (j + 1) * L 0 := by ring
  calc ∑ j ∈ range m, L j ≤ ∑ j ∈ range m, δ ^ j * L 0 := sum_le_sum fun j _ => pt j
    _ = (∑ j ∈ range m, δ ^ j) * L 0 := by rw [sum_mul]
    _ = (δ ^ m - 1) / (δ - 1) * L 0 := by rw [geom_sum_eq (by linarith)]

/-- **(U′) chain.** -/
theorem run_chain (a k : ℕ → ℕ) (m : ℕ) (ha : ∀ j, 1 ≤ a j)
    (hk : ∀ j, 2 ^ k j ≤ a j + 1)
    (hs : ∀ j, 2 * (a (j + 1) : ℝ) < ((a j : ℝ) + 1) ^ Real.logb 2 3) :
    ((∑ j ∈ range m, k j : ℕ) : ℝ) ≤
      (Real.logb 2 3 ^ m - 1) / (Real.logb 2 3 - 1) * Real.logb 2 ((a 0 : ℝ) + 1) := by
  set δ := Real.logb 2 3
  have hδ : 1 < δ := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  set L : ℕ → ℝ := fun j => Real.logb 2 ((a j : ℝ) + 1)
  have pos : ∀ j, (0 : ℝ) < (a j : ℝ) + 1 := fun j => by positivity
  have kle : ∀ j, (k j : ℝ) ≤ L j := by
    intro j
    show (k j : ℝ) ≤ Real.logb 2 ((a j : ℝ) + 1)
    rw [Real.le_logb_iff_rpow_le (by norm_num) (pos j), Real.rpow_natCast]
    exact_mod_cast hk j
  have step : ∀ j, L (j + 1) ≤ δ * L j := by
    intro j
    show Real.logb 2 ((a (j + 1) : ℝ) + 1) ≤ δ * Real.logb 2 ((a j : ℝ) + 1)
    have e := succ_le (hs j) (rpow_ge_two (ha j))
    calc Real.logb 2 ((a (j + 1) : ℝ) + 1)
        ≤ Real.logb 2 (((a j : ℝ) + 1) ^ δ) :=
          Real.logb_le_logb_of_le (by norm_num) (pos _) e
      _ = δ * Real.logb 2 ((a j : ℝ) + 1) := Real.logb_rpow_eq_mul_logb_of_pos (pos j)
  have h0 : 0 ≤ L 0 := by
    show 0 ≤ Real.logb 2 ((a 0 : ℝ) + 1)
    apply Real.logb_nonneg (by norm_num)
    have : (0 : ℝ) ≤ a 0 := by positivity
    linarith
  push_cast
  exact (sum_le_sum fun j _ => kle j).trans (geom_bound L hδ h0 step m)

end CollatzConjecture.RunChainBound
