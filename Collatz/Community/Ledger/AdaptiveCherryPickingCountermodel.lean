import Mathlib

namespace CollatzConjecture.AdaptiveCherryPickingCountermodel

/-- Diagonal cluster data on `n` windows: window `i` is concentrated
entirely at the adaptively chosen point `i`. -/
def cluster (n : ℕ) (i j : Fin n) : ℚ := if i = j then 1 else 0

/-- The fixed-window average (density) of every window is exactly `1 / n`. -/
theorem fixed_window_average (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (∑ j : Fin n, cluster n i j) / n = 1 / n := by
  have hsum : (∑ j : Fin n, cluster n i j) = 1 := by
    simp [cluster]
  rw [hsum]

/-- Adaptive choice of the peak point in each window attains density `1`,
independently of how small the fixed-window density `1 / n` is. -/
theorem adaptive_peak (n : ℕ) (i : Fin n) : cluster n i i = 1 := by
  simp [cluster]

/-- Sharpness of the `|T|` factor: with `n` windows, fixed density `1 / n`
coexists with adaptive peak `1 = n * (1 / n)`. Hence no bound of the form
`adaptive peak ≤ C * fixed density` with `C < n` follows from fixed-window
averages alone, for any `n ≥ 1`. -/
theorem factor_sharp (n : ℕ) (hn : 0 < n) (C : ℚ) (hC : C < n) :
    ¬ ∀ i : Fin n, cluster n i i ≤ C * ((∑ j : Fin n, cluster n i j) / n) := by
  intro h
  obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hi := h i
  rw [adaptive_peak, fixed_window_average n hn i] at hi
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have : C * (1 / n) < 1 := by
    rw [mul_one_div, div_lt_one hnq]
    exact hC
  linarith

/-- The matching upper bound from fixed averages alone, for nonnegative
data: a single entry is at most `n` times its window average. Together with
`factor_sharp`, the factor `n = |T|` is exactly optimal. -/
theorem peak_le_card_mul_average (n : ℕ) (hn : 0 < n)
    (f : Fin n → Fin n → ℚ) (hf : ∀ i j, 0 ≤ f i j) (i j : Fin n) :
    f i j ≤ n * ((∑ k : Fin n, f i k) / n) := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  rw [mul_div_cancel₀ _ (ne_of_gt hnq)]
  exact Finset.single_le_sum (fun k _ => hf i k) (Finset.mem_univ j)

end CollatzConjecture.AdaptiveCherryPickingCountermodel
