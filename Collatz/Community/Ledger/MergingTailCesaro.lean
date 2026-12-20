import Mathlib

/-! Cesaro/window merging-tail companion (lean-d, consumer:
thinking-f residual phase-averaging / persistence). Eventual
coefficient floor delta gives Cesaro average of the shifted
offset at most tv a / (delta * N), hence tending to zero, and
window sums decaying geometrically in the window start.
Abstract only: concrete-kernel contraction, persistence,
uniform gamma and StepOnS are NOT established. -/

namespace MergingTailCesaro

open Finset Filter Topology

/-- Eventual telescoping bound on shifted partial sums. -/
theorem delta_mul_sum_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    ∀ N : ℕ, δ * (∑ t ∈ Finset.range N, tv (a + t))
      ≤ tv a - tv (a + N) := by
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hδtv : δ * tv (a + n)
        ≤ tv (a + n) - tv (a + (n + 1)) := by
      have h1 : δ * tv (a + n) ≤ d (a + n) * tv (a + n) :=
        mul_le_mul_of_nonneg_right
          (hd (a + n) (Nat.le_add_right a n)) (htv (a + n))
      have h2 := hstep (a + n)
      have heq : a + n + 1 = a + (n + 1) := by ring
      rw [heq] at h2
      have h3 : (1 - d (a + n)) * tv (a + n)
          = tv (a + n) - d (a + n) * tv (a + n) := by ring
      linarith
    have hdist : δ * ((∑ t ∈ Finset.range n, tv (a + t))
        + tv (a + n))
        = δ * (∑ t ∈ Finset.range n, tv (a + t))
          + δ * tv (a + n) := by ring
    rw [hdist]
    linarith

/-- Geometric decay after the eventual threshold. -/
theorem tv_add_le_pow {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    ∀ n : ℕ, tv (a + n) ≤ (1 - δ) ^ n * tv a := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : tv (a + (n + 1)) ≤ (1 - δ) * tv (a + n) := by
      have heq : a + (n + 1) = (a + n) + 1 := by ring
      rw [heq]
      have h2 : (1 - d (a + n)) * tv (a + n)
          ≤ (1 - δ) * tv (a + n) :=
        mul_le_mul_of_nonneg_right
          (by linarith [hd (a + n) (Nat.le_add_right a n)])
          (htv (a + n))
      linarith [hstep (a + n)]
    have h3 : (1 - δ) * tv (a + n)
        ≤ (1 - δ) * ((1 - δ) ^ n * tv a) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have h4 : (1 - δ) * ((1 - δ) ^ n * tv a)
        = (1 - δ) ^ (n + 1) * tv a := by
      rw [pow_succ]; ring
    linarith

/-- Cesaro average bound for the shifted offset. -/
theorem cesaro_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) {N : ℕ} (hN : 0 < N) :
    (∑ t ∈ Finset.range N, tv (a + t)) / N
      ≤ tv a / (δ * N) := by
  have h := delta_mul_sum_le hstep htv a hd N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_div_iff₀ hN' (by positivity : (0:ℝ) < δ * N)]
  have h2 : (∑ t ∈ Finset.range N, tv (a + t)) * (δ * N)
      = N * (δ * (∑ t ∈ Finset.range N, tv (a + t))) := by ring
  rw [h2]
  have h3 : N * (δ * (∑ t ∈ Finset.range N, tv (a + t)))
      ≤ N * (tv a - tv (a + N)) :=
    mul_le_mul_of_nonneg_left h (le_of_lt hN')
  have h4 : N * (tv a - tv (a + N)) ≤ tv a * N := by
    have := htv (a + N)
    nlinarith [hN', this]
  linarith

/-- Cesaro average of the shifted offset tends to zero. -/
theorem cesaro_tendsto_zero {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    Tendsto (fun N : ℕ =>
      (∑ t ∈ Finset.range N, tv (a + t)) / N) atTop (𝓝 0) := by
  have hbound : ∀ᶠ N : ℕ in atTop,
      (∑ t ∈ Finset.range N, tv (a + t)) / N
        ≤ tv a / δ / N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have h := cesaro_le hδ0 hstep htv a hd hN
    have heq : tv a / (δ * (N : ℝ)) = tv a / δ / N := by
      rw [div_div]
    rwa [heq] at h
  have hnonneg : ∀ N : ℕ, 0 ≤
      (∑ t ∈ Finset.range N, tv (a + t)) / N := by
    intro N
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun t _ => htv (a + t))
  have hlim : Tendsto (fun N : ℕ => tv a / δ / N)
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop
      tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Eventually.of_forall hnonneg)
    hbound hlim

/-- Window sum bound decaying in the window start. -/
theorem window_sum_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (N M : ℕ) :
    (∑ t ∈ Finset.range M, tv (a + N + t))
      ≤ (1 - δ) ^ N * tv a / δ := by
  have h := delta_mul_sum_le hstep htv (a + N)
    (fun t ht => hd t (by omega)) M
  have hsum : (∑ t ∈ Finset.range M, tv (a + N + t))
      ≤ tv (a + N) / δ := by
    rw [le_div_iff₀ hδ0]
    have hN2 := htv (a + N + M)
    linarith [mul_comm δ (∑ t ∈ Finset.range M, tv (a + N + t))]
  have hdecay := tv_add_le_pow hδ1 hstep htv a hd N
  have hdiv : tv (a + N) / δ ≤ (1 - δ) ^ N * tv a / δ := by
    have h := mul_le_mul_of_nonneg_right hdecay
      (le_of_lt (inv_pos.mpr hδ0))
    simpa [div_eq_mul_inv] using h
  exact le_trans hsum hdiv

end MergingTailCesaro
