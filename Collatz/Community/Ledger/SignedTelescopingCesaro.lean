import Mathlib

namespace SignedTelescopingCesaro

open Finset

/-- Signed telescoping over a finite range. -/
theorem signed_telescoping (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (a (i + 1) - a i) = a n - a 0 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- Cesaro mean bound: if every term is at most c, so is the average. -/
theorem cesaro_le {x : ℕ → ℝ} {c : ℝ} (n : ℕ) (hn : 0 < n)
    (h : ∀ i < n, x i ≤ c) :
    (∑ i ∈ Finset.range n, x i) / n ≤ c := by
  have hsum : ∑ i ∈ Finset.range n, x i ≤ n * c := by
    calc ∑ i ∈ Finset.range n, x i
        ≤ ∑ _i ∈ Finset.range n, c :=
          Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)
      _ = n * c := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [div_le_iff₀ (by exact_mod_cast hn)]
  linarith

/-- FOI-style conditional: variance/Cesaro hypotheses as explicit inputs
    imply the averaged bound; no pointwise conclusion is drawn. -/
theorem cesaro_foi_conditional {x : ℕ → ℝ} {c v : ℝ} (n : ℕ) (hn : 0 < n)
    (hvar : v ≤ c) (hmean : (∑ i ∈ Finset.range n, x i) / n ≤ v) :
    (∑ i ∈ Finset.range n, x i) / n ≤ c :=
  le_trans hmean hvar

end SignedTelescopingCesaro
