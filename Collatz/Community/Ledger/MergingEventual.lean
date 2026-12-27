import Mathlib

/-! Eventual merging-coefficient companion (lean-d, consumer:
thinking-f residual phase-averaging / persistence). If the
varying coefficients d t are bounded below by delta only
eventually (t >= a), the offset sequence still decays
geometrically from tv a, its window sum is at most
tv a / delta, and its window Cesaro average is at most
tv a / (delta * N). Abstract only: concrete-kernel
contraction, persistence, uniform gamma and StepOnS are
NOT established. -/

namespace MergingEventual

open Finset

/-- One eventual step is dominated by the constant-delta step. -/
theorem step_le_const_of_ge {tv d : ℕ → ℝ} {δ : ℝ}
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) {a t : ℕ} (hat : a ≤ t)
    (hd : ∀ s, a ≤ s → δ ≤ d s) :
    tv (t + 1) ≤ (1 - δ) * tv t := by
  have h1 : (1 - d t) * tv t ≤ (1 - δ) * tv t :=
    mul_le_mul_of_nonneg_right (by linarith [hd t hat]) (htv t)
  linarith [hstep t]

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
      exact step_le_const_of_ge hstep htv (Nat.le_add_right a n) hd
    have h2 : (1 - δ) * tv (a + n)
        ≤ (1 - δ) * ((1 - δ) ^ n * tv a) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have h3 : (1 - δ) * ((1 - δ) ^ n * tv a)
        = (1 - δ) ^ (n + 1) * tv a := by
      rw [pow_succ]; ring
    linarith

/-- Eventual offset-window telescoping. -/
theorem delta_mul_window_sum_le {tv d : ℕ → ℝ} {δ : ℝ}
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

/-- Eventual window Cesaro average at most tv a / (delta * N). -/
theorem window_avg_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t)
    {N : ℕ} (hN : 0 < N) :
    (∑ t ∈ Finset.range N, tv (a + t)) / N
      ≤ tv a / (δ * N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hwin : (∑ t ∈ Finset.range N, tv (a + t)) ≤ tv a / δ := by
    rw [le_div_iff₀ hδ0]
    have h := delta_mul_window_sum_le hstep htv a hd N
    have hN2 := htv (a + N)
    linarith [mul_comm δ (∑ t ∈ Finset.range N, tv (a + t))]
  calc (∑ t ∈ Finset.range N, tv (a + t)) / N
      ≤ (tv a / δ) / N :=
        div_le_div_of_nonneg_right hwin (le_of_lt hN')
    _ = tv a / (δ * N) := by rw [div_div]

end MergingEventual
