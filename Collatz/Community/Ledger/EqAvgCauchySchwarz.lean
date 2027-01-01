import Mathlib.Tactic
import Mathlib.Algebra.Order.Chebyshev

/-!
# EQ-avg: per-level Cauchy–Schwarz and geometric decay core

Abstract core of the EQ-avg implication: from a level decay
`∑_{ord a = 3^r} |μ̂_r(a)|² ≤ C λ^r` (`λ < 1/3`) for the `c_W` law,
Cauchy–Schwarz per level plus `∑_a |S_a|² ≤ C 3^r / H` bounds the
averaged trailing-even shift count. The `c_W` law, Fourier coefficients
and shift sums are inputs/hypotheses here; what is certified is the
Cauchy–Schwarz step, its combination with the level bound, and the
geometric decay summation `∑_{r<R} C λ^r ≤ C / (1 - λ)`.
-/

namespace CollatzConjecture.EqAvgCauchySchwarz

/-- Per-level Cauchy–Schwarz: `(∑ |S_a|)² ≤ card * ∑ |S_a|²`. -/
theorem cs_level {ι : Type*} (s : Finset ι) (S : ι → ℝ) :
    (∑ a ∈ s, |S a|) ^ 2 ≤ s.card * ∑ a ∈ s, |S a| ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
    (fun a => |S a|)
  simpa using h

/-- Combined level bound: if `∑ |S_a|² ≤ C * 3^r / H` then
`(∑ |S_a|)² ≤ card * (C * 3^r / H)`. -/
theorem cs_level_bound {ι : Type*} (s : Finset ι) (S : ι → ℝ)
    {C H : ℝ} {r : ℕ} (hcard : (0 : ℝ) ≤ s.card)
    (hlevel : ∑ a ∈ s, |S a| ^ 2 ≤ C * 3 ^ r / H) :
    (∑ a ∈ s, |S a|) ^ 2 ≤ s.card * (C * 3 ^ r / H) :=
  le_trans (cs_level s S) (mul_le_mul_of_nonneg_left hlevel hcard)

/-- Geometric decay summation: `∑_{r<R} C λ^r ≤ C / (1 - λ)` for
`C ≥ 0`, `0 ≤ λ < 1` (in particular the `λ < 1/3` regime). -/
theorem geom_decay_sum {C lam : ℝ} (hC : 0 ≤ C) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (R : ℕ) :
    ∑ r ∈ Finset.range R, C * lam ^ r ≤ C / (1 - lam) := by
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - lam)]
  have hmul : (∑ r ∈ Finset.range R, C * lam ^ r) * (1 - lam)
      = C * (1 - lam ^ R) := by
    rw [← Finset.mul_sum]
    have h := geom_sum_mul lam R
    nlinarith [h]
  rw [hmul]
  nlinarith [mul_nonneg hC (pow_nonneg hlam0 R)]

end CollatzConjecture.EqAvgCauchySchwarz
