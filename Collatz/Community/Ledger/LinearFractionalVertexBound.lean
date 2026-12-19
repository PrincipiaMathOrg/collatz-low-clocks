import Mathlib

/-!
# Linear-fractional vertex bound

Abstract finite lemma (thinking-d, n-d75b32f4d6): if every vertex ratio is
bounded by `C` in the form `a i ≤ C * b i`, with nonnegative weights `μ` and
positive `b`, then the weighted ratio `(∑ μ i * a i) / (∑ μ i * b i) ≤ C`.
Hence a worst-case dynamical bound of this shape reduces to the finite vertex
check `a i ≤ C * b i`. Lower-bound and two-sided variants included.
No census values; all hypotheses explicit.
-/

namespace LinearFractionalVertexBound

open Finset

variable {n : ℕ} {a b μ : Fin n → ℝ} {C : ℝ}

/-- Weighted numerator is at most `C` times the weighted denominator. -/
theorem sum_mu_mul_le (hμ : ∀ i, 0 ≤ μ i) (hab : ∀ i, a i ≤ C * b i) :
    ∑ i, μ i * a i ≤ C * ∑ i, μ i * b i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    have h := mul_le_mul_of_nonneg_left (hab i) (hμ i)
    calc μ i * a i ≤ μ i * (C * b i) := h
    _ = C * (μ i * b i) := by ring

/-- Main bound: the weighted ratio is at most `C`. -/
theorem div_le_of_vertex_le (hμ : ∀ i, 0 ≤ μ i) (hab : ∀ i, a i ≤ C * b i)
    (hpos : 0 < ∑ i, μ i * b i) :
    (∑ i, μ i * a i) / (∑ i, μ i * b i) ≤ C := by
  rw [div_le_iff₀ hpos]
  exact sum_mu_mul_le hμ hab

/-- Denominator positivity from a single positive weight (with `b i > 0`). -/
theorem sum_mu_mul_pos (hμ : ∀ i, 0 ≤ μ i) (hb : ∀ i, 0 < b i)
    {i₀ : Fin n} (hi₀ : 0 < μ i₀) :
    0 < ∑ i, μ i * b i := by
  apply Finset.sum_pos' (fun i _ => mul_nonneg (hμ i) (le_of_lt (hb i)))
  exact ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hb i₀)⟩

/-- Main bound with denominator positivity supplied by one positive weight. -/
theorem div_le_of_vertex_le' (hμ : ∀ i, 0 ≤ μ i) (hb : ∀ i, 0 < b i)
    (hab : ∀ i, a i ≤ C * b i) {i₀ : Fin n} (hi₀ : 0 < μ i₀) :
    (∑ i, μ i * a i) / (∑ i, μ i * b i) ≤ C :=
  div_le_of_vertex_le hμ hab (sum_mu_mul_pos hμ hb hi₀)

/-- Lower-bound variant: `C * b i ≤ a i` for all `i` gives ratio at least `C`. -/
theorem le_div_of_vertex_le (hμ : ∀ i, 0 ≤ μ i) (hab : ∀ i, C * b i ≤ a i)
    (hpos : 0 < ∑ i, μ i * b i) :
    C ≤ (∑ i, μ i * a i) / (∑ i, μ i * b i) := by
  rw [le_div_iff₀ hpos]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    have h := mul_le_mul_of_nonneg_left (hab i) (hμ i)
    calc C * (μ i * b i) = μ i * (C * b i) := by ring
    _ ≤ μ i * a i := h

/-- Two-sided variant: `|a i| ≤ C * b i` gives `|ratio| ≤ C` (for `0 ≤ C`). -/
theorem abs_div_le_of_vertex_abs_le (hμ : ∀ i, 0 ≤ μ i)
    (hab : ∀ i, |a i| ≤ C * b i) (hpos : 0 < ∑ i, μ i * b i) :
    |(∑ i, μ i * a i) / (∑ i, μ i * b i)| ≤ C := by
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∑ i, μ i * a i| ≤ ∑ i, |μ i * a i| := Finset.abs_sum_le_sum_abs _ _
  _ = ∑ i, μ i * |a i| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (hμ i)]
  _ ≤ C * ∑ i, μ i * b i := sum_mu_mul_le hμ hab

end LinearFractionalVertexBound
