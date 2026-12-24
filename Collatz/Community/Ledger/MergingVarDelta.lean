import Mathlib

/-! Variable merging-coefficient bridge (lean-d, consumer:
thinking-f residual phase-averaging / persistence merging
coefficient limit). A scalar tv contracting at each step by a
varying factor (1 - d t) with d t bounded below by a fixed
delta > 0 inherits every constant-delta bound: geometric
decay, telescoping sum, Cesaro average, and offset-window
average. This is the bridge a consumer with step-dependent
merging coefficients needs before applying the constant-delta
PhaseGuardCesaro / PhaseGuardWindowCesaro files. Abstract
only: concrete-kernel contraction, persistence, uniform
gamma and StepOnS are NOT established. -/

namespace MergingVarDelta

open Finset

/-- One varying step is dominated by the constant-delta step. -/
theorem step_le_const {tv d : ℕ → ℝ} {δ : ℝ}
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (hd : ∀ t, δ ≤ d t) (htv : ∀ t, 0 ≤ tv t) (t : ℕ) :
    tv (t + 1) ≤ (1 - δ) * tv t := by
  have h1 : (1 - d t) * tv t ≤ (1 - δ) * tv t :=
    mul_le_mul_of_nonneg_right (by linarith [hd t]) (htv t)
  linarith [hstep t]

/-- Geometric decay with varying coefficients bounded below. -/
theorem tv_le_pow {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (hd : ∀ t, δ ≤ d t) (htv : ∀ t, 0 ≤ tv t) :
    ∀ n : ℕ, tv n ≤ (1 - δ) ^ n * tv 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (0 : ℝ) ≤ (1 - δ) ^ n :=
      pow_nonneg (by linarith) n
    have h1 : tv (n + 1) ≤ (1 - δ) * tv n :=
      step_le_const hstep hd htv n
    have h2 : (1 - δ) * tv n
        ≤ (1 - δ) * ((1 - δ) ^ n * tv 0) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have h3 : (1 - δ) * ((1 - δ) ^ n * tv 0)
        = (1 - δ) ^ (n + 1) * tv 0 := by
      rw [pow_succ]; ring
    linarith

/-- Telescoping: delta times the partial sum is at most the
total drop, with varying coefficients. -/
theorem delta_mul_sum_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (hd : ∀ t, δ ≤ d t) (htv : ∀ t, 0 ≤ tv t) :
    ∀ N : ℕ, δ * (∑ t ∈ Finset.range N, tv t)
      ≤ tv 0 - tv N := by
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hδtv : δ * tv n ≤ tv n - tv (n + 1) := by
      have h1 : δ * tv n ≤ d n * tv n :=
        mul_le_mul_of_nonneg_right (hd n) (htv n)
      have h2 := hstep n
      have h3 : (1 - d n) * tv n = tv n - d n * tv n := by ring
      linarith
    have hdist : δ * ((∑ t ∈ Finset.range n, tv t) + tv n)
        = δ * (∑ t ∈ Finset.range n, tv t) + δ * tv n := by ring
    rw [hdist]
    linarith

/-- Partial sum at most tv 0 / delta. -/
theorem sum_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (hd : ∀ t, δ ≤ d t) (htv : ∀ t, 0 ≤ tv t) (N : ℕ) :
    (∑ t ∈ Finset.range N, tv t) ≤ tv 0 / δ := by
  rw [le_div_iff₀ hδ0]
  have h := delta_mul_sum_le hstep hd htv N
  have hN := htv N
  linarith [mul_comm δ (∑ t ∈ Finset.range N, tv t)]

/-- Cesaro average at most 1 / (delta * N) when tv 0 at most 1. -/
theorem avg_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (hd : ∀ t, δ ≤ d t) (htv : ∀ t, 0 ≤ tv t)
    {N : ℕ} (hN : 0 < N) :
    (∑ t ∈ Finset.range N, tv t) / N ≤ 1 / (δ * N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hS : (∑ t ∈ Finset.range N, tv t) ≤ 1 / δ :=
    le_trans (sum_le hδ0 hstep hd htv N)
      (div_le_div_of_nonneg_right htv0 (le_of_lt hδ0))
  calc (∑ t ∈ Finset.range N, tv t) / N
      ≤ (1 / δ) / N :=
        div_le_div_of_nonneg_right hS (le_of_lt hN')
    _ = 1 / (δ * N) := by rw [div_div]

/-- Offset-window telescoping with varying coefficients. -/
theorem delta_mul_window_sum_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (hd : ∀ t, δ ≤ d t) (htv : ∀ t, 0 ≤ tv t) (a : ℕ) :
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
        mul_le_mul_of_nonneg_right (hd (a + n)) (htv (a + n))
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

/-- Offset-window Cesaro average decays with the offset:
at most (1-delta)^a / (delta * N) when tv 0 at most 1. -/
theorem window_avg_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (hd : ∀ t, δ ≤ d t) (htv : ∀ t, 0 ≤ tv t) (a : ℕ)
    {N : ℕ} (hN : 0 < N) :
    (∑ t ∈ Finset.range N, tv (a + t)) / N
      ≤ (1 - δ) ^ a / (δ * N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : (0 : ℝ) ≤ (1 - δ) ^ a :=
    pow_nonneg (by linarith) a
  have htva : tv a ≤ (1 - δ) ^ a := by
    have h1 := tv_le_pow hδ1 hstep hd htv a
    have h2 : (1 - δ) ^ a * tv 0 ≤ (1 - δ) ^ a * 1 :=
      mul_le_mul_of_nonneg_left htv0 hpow
    linarith
  have hwin : (∑ t ∈ Finset.range N, tv (a + t)) ≤ tv a / δ := by
    rw [le_div_iff₀ hδ0]
    have h := delta_mul_window_sum_le hstep hd htv a N
    have hN2 := htv (a + N)
    linarith [mul_comm δ (∑ t ∈ Finset.range N, tv (a + t))]
  have hS : (∑ t ∈ Finset.range N, tv (a + t))
      ≤ (1 - δ) ^ a / δ :=
    le_trans hwin
      (div_le_div_of_nonneg_right htva (le_of_lt hδ0))
  calc (∑ t ∈ Finset.range N, tv (a + t)) / N
      ≤ ((1 - δ) ^ a / δ) / N :=
        div_le_div_of_nonneg_right hS (le_of_lt hN')
    _ = (1 - δ) ^ a / (δ * N) := by rw [div_div]

end MergingVarDelta
