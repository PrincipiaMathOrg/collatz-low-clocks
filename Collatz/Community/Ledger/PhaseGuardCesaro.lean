import Mathlib
import Collatz.Community.Ledger.PhaseGuardThreshold

/-! Phase-guard Cesaro companion (lean-d, consumer:
thinking-f residual phase-averaging). Contraction gives a
telescoping bound delta * sum of tv over any window, hence
an explicit Cesaro average bound. Abstract only:
concrete-kernel contraction, persistence, uniform gamma
and StepOnS are NOT established. -/

namespace PhaseGuardCesaro

open Finset

/-- Pointwise geometric decay from contraction. -/
theorem tv_le_pow {tv : ℕ → ℝ} {δ : ℝ}
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (hδ1 : δ ≤ 1) :
    ∀ t : ℕ, tv t ≤ (1 - δ) ^ t * tv 0 := by
  intro t
  induction t with
  | zero => simp
  | succ n ih =>
    have hnonneg : (0 : ℝ) ≤ 1 - δ := by linarith
    calc tv (n + 1) ≤ (1 - δ) * tv n := hstep n
      _ ≤ (1 - δ) * ((1 - δ) ^ n * tv 0) :=
          mul_le_mul_of_nonneg_left ih hnonneg
      _ = (1 - δ) ^ (n + 1) * tv 0 := by ring

/-- Telescoping: delta times any partial sum is at most
tv 0 minus the endpoint value. -/
theorem delta_mul_sum_le {tv : ℕ → ℝ} {δ : ℝ}
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t) :
    ∀ N : ℕ, δ * (∑ t ∈ Finset.range N, tv t)
      ≤ tv 0 - tv N := by
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hδtv : δ * tv n ≤ tv n - tv (n + 1) := by
      have h := hstep n
      linarith
    have : δ * ((∑ t ∈ Finset.range n, tv t) + tv n)
        = δ * (∑ t ∈ Finset.range n, tv t) + δ * tv n := by
      ring
    rw [this]
    linarith

/-- Partial sums are uniformly bounded by tv 0 / delta. -/
theorem sum_le {tv : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (N : ℕ) :
    (∑ t ∈ Finset.range N, tv t) ≤ tv 0 / δ := by
  rw [le_div_iff₀ hδ0]
  have h := delta_mul_sum_le hstep N
  have hN := htv N
  linarith [mul_comm δ (∑ t ∈ Finset.range N, tv t)]

/-- With tv 0 at most 1, partial sums are at most 1/delta. -/
theorem sum_le_inv_delta {tv : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (N : ℕ) :
    (∑ t ∈ Finset.range N, tv t) ≤ 1 / δ := by
  refine le_trans (sum_le hδ0 hstep htv N) ?_
  apply div_le_div_of_nonneg_right htv0 (le_of_lt hδ0)

/-- Cesaro average bound: the mean of tv over N phases
is at most 1 / (delta * N). -/
theorem avg_le {tv : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) {N : ℕ} (hN : 0 < N) :
    (∑ t ∈ Finset.range N, tv t) / N ≤ 1 / (δ * N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  calc (∑ t ∈ Finset.range N, tv t) / N
      ≤ (1 / δ) / N :=
        div_le_div_of_nonneg_right
          (sum_le_inv_delta hδ0 htv0 hstep htv N)
          (le_of_lt hN')
    _ = 1 / (δ * N) := by rw [div_div]

/-- Threshold form: past floor(1/(delta*eps)) phases the
Cesaro average is at most eps. -/
theorem avg_le_eps_of_ge {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps)
    {N : ℕ} (hN : 0 < N)
    (hge : 1 / (δ * eps) ≤ N) :
    (∑ t ∈ Finset.range N, tv t) / N ≤ eps := by
  refine le_trans (avg_le hδ0 htv0 hstep htv hN) ?_
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < δ * N)]
  have h1 : (1 : ℝ) ≤ δ * eps * N := by
    have h := (div_le_iff₀ (by positivity :
      (0 : ℝ) < δ * eps)).mp hge
    linarith [h]
  calc (1 : ℝ) ≤ δ * eps * N := h1
    _ = eps * (δ * N) := by ring

end PhaseGuardCesaro
