import Mathlib

/-!
# Mean-to-`p₀` lemma for nonincreasing pmfs

`sq_sum_le` : if `0 ≤ a t ≤ a 0` for all `t`, then
`(∑_{t<N} a_t)^2 ≤ a_0 · ∑_{t<N} (2t+1) a_t`
(pair `a_s a_t ≤ a_0 a_t` for `s < t`, and `a_t^2 ≤ a_0 a_t`).
`p0_ge` : a nonincreasing pmf on `{0, …, N-1}` with mean `μ` has `a_0 ≥ 1/(2μ+1)`
(sharp: the uniform pmf on `{0, …, n-1}` has `μ = (n-1)/2`, `a_0 = 1/n`).
Only `a_t ≤ a_0` is used, not full monotonicity.
-/

namespace CollatzConjecture.MeanToP0

open Finset

theorem sq_sum_le (a : ℕ → ℝ) (h0 : ∀ t, 0 ≤ a t) (hmax : ∀ t, a t ≤ a 0) (N : ℕ) :
    (∑ t ∈ range N, a t) ^ 2 ≤ a 0 * ∑ t ∈ range N, (2 * (t : ℝ) + 1) * a t := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ]
    have hS : ∑ t ∈ range N, a t ≤ N * a 0 := by
      calc ∑ t ∈ range N, a t ≤ ∑ t ∈ range N, a 0 := sum_le_sum (fun t _ => hmax t)
        _ = N * a 0 := by simp
    have hN := h0 N
    have hNm := hmax N
    nlinarith [mul_le_mul_of_nonneg_right hS hN, mul_le_mul_of_nonneg_right hNm hN]

theorem p0_ge (a : ℕ → ℝ) (h0 : ∀ t, 0 ≤ a t) (hmono : Antitone a) (N : ℕ)
    (hsum : ∑ t ∈ range N, a t = 1) (μ : ℝ) (hmu : ∑ t ∈ range N, (t : ℝ) * a t = μ) :
    1 / (2 * μ + 1) ≤ a 0 := by
  have h := sq_sum_le a h0 (fun t => hmono (Nat.zero_le t)) N
  have e : ∑ t ∈ range N, (2 * (t : ℝ) + 1) * a t =
      2 * ∑ t ∈ range N, (t : ℝ) * a t + ∑ t ∈ range N, a t := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    ring
  rw [e, hmu, hsum] at h
  have hmu0 : 0 ≤ μ := hmu ▸ sum_nonneg (fun t _ => mul_nonneg (Nat.cast_nonneg t) (h0 t))
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end CollatzConjecture.MeanToP0
