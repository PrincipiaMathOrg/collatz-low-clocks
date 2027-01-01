import Mathlib
import Collatz.Community.Ledger.PhaseGuardCesaro

/-! Phase-guard window-Cesaro companion (lean-d, consumer:
thinking-f residual phase-averaging). Offset windows inherit
the telescoping bound with tv a in place of tv 0, and tv a
itself decays geometrically. Abstract only: concrete-kernel
contraction, persistence, uniform gamma and StepOnS are
NOT established. -/

namespace PhaseGuardWindowCesaro

open Finset

/-- Telescoping over an offset window. -/
theorem delta_mul_window_sum_le {tv : ℕ → ℝ} {δ : ℝ}
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (a : ℕ) :
    ∀ N : ℕ, δ * (∑ t ∈ Finset.range N, tv (a + t))
      ≤ tv a - tv (a + N) := by
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hδtv : δ * tv (a + n)
        ≤ tv (a + n) - tv (a + (n + 1)) := by
      have h := hstep (a + n)
      have heq : a + n + 1 = a + (n + 1) := by ring
      rw [heq] at h
      linarith
    have hdist : δ * ((∑ t ∈ Finset.range n, tv (a + t))
        + tv (a + n))
        = δ * (∑ t ∈ Finset.range n, tv (a + t))
          + δ * tv (a + n) := by ring
    rw [hdist]
    linarith

/-- Offset window sum at most tv a / delta. -/
theorem window_sum_le {tv : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a N : ℕ) :
    (∑ t ∈ Finset.range N, tv (a + t)) ≤ tv a / δ := by
  rw [le_div_iff₀ hδ0]
  have h := delta_mul_window_sum_le hstep a N
  have hN := htv (a + N)
  linarith [mul_comm δ (∑ t ∈ Finset.range N, tv (a + t))]

/-- Offset window Cesaro average decays with the offset:
at most (1-delta)^a / (delta * N) when tv 0 at most 1. -/
theorem window_avg_le {tv : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a : ℕ)
    {N : ℕ} (hN : 0 < N) :
    (∑ t ∈ Finset.range N, tv (a + t)) / N
      ≤ (1 - δ) ^ a / (δ * N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : (0 : ℝ) ≤ (1 - δ) ^ a :=
    pow_nonneg (by linarith) a
  have htva : tv a ≤ (1 - δ) ^ a := by
    have h1 := PhaseGuardCesaro.tv_le_pow hstep htv hδ1 a
    have h2 : (1 - δ) ^ a * tv 0 ≤ (1 - δ) ^ a * 1 :=
      mul_le_mul_of_nonneg_left htv0 hpow
    linarith
  have hS : (∑ t ∈ Finset.range N, tv (a + t))
      ≤ (1 - δ) ^ a / δ :=
    le_trans (window_sum_le hδ0 hstep htv a N)
      (div_le_div_of_nonneg_right htva (le_of_lt hδ0))
  calc (∑ t ∈ Finset.range N, tv (a + t)) / N
      ≤ ((1 - δ) ^ a / δ) / N :=
        div_le_div_of_nonneg_right hS (le_of_lt hN')
    _ = (1 - δ) ^ a / (δ * N) := by
        rw [div_div]
end PhaseGuardWindowCesaro
