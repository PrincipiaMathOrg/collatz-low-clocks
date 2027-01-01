import Mathlib

/-!
# KL divergence to uniform on the 3-point simplex (part373 findings, item (ii))

For `p : Fin 3 → ℝ` with `p ≥ 0`, `∑ p = 1`, and `D(p ‖ uniform) = ∑ p_i log (3 p_i)`
(with `0 log 0 = 0`):

* `kl_le_chi`: `D(p ‖ uniform) ≤ 3 ∑ (p_i - 1/3)^2` (the `χ²` divergence), from `log t ≤ t - 1`;
* `kl_le_l1`: `D(p ‖ uniform) ≤ 2 ‖p - uniform‖₁`, i.e. the explicit constant `C = 2`.
-/

namespace CollatzConjecture.TernaryKLBound


open Real

/-- `D(p ‖ uniform)` on three points. -/
noncomputable def kl (p : Fin 3 → ℝ) : ℝ := ∑ i, p i * Real.log (3 * p i)

theorem term_le {x : ℝ} (hx : 0 ≤ x) : x * Real.log (3 * x) ≤ x * (3 * x - 1) := by
  rcases hx.lt_or_eq with h | h
  · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hx
  · subst h; simp

theorem kl_le_chi (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    kl p ≤ 3 * ∑ i, (p i - 1 / 3) ^ 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => term_le (hp i)
  unfold kl
  refine h.trans (le_of_eq ?_)
  simp only [Fin.sum_univ_three] at hs ⊢
  linear_combination hs

theorem sq_le_abs {x : ℝ} (h : |x| ≤ 2 / 3) : 3 * x ^ 2 ≤ 2 * |x| := by
  have : x ^ 2 = |x| * |x| := by rw [← sq_abs, sq]
  nlinarith [abs_nonneg x]

/-- `D(p ‖ uniform) ≤ 2 ‖p - uniform‖₁` on the 3-point simplex. -/
theorem kl_le_l1 (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    kl p ≤ 2 * ∑ i, |p i - 1 / 3| := by
  refine (kl_le_chi p hp hs).trans ?_
  have hle : ∀ i, p i ≤ 1 := fun i => by
    simp only [Fin.sum_univ_three] at hs
    fin_cases i <;> simp <;> linarith [hp 0, hp 1, hp 2]
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    sq_le_abs (abs_le.2 ⟨by linarith [hp i], by linarith [hle i]⟩)

end CollatzConjecture.TernaryKLBound
