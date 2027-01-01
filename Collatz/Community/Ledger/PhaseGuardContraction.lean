import Mathlib

/-! Phase-guard contraction iteration (lean-d companion to
lean-48273ce8bd3f PhaseGuardTVBound; do-not-submit until that lands).
Abstract only: a per-step TV contraction factor 1 - delta iterates to
(1 - delta)^t, and the accumulated TV error is at most 1/delta.
Persistence, uniform gamma and StepOnS are NOT established; no
concrete kernel and no per-step overlap for any concrete chain is
asserted. -/

namespace PhaseGuardContraction

open Finset

/-- Iterated contraction: if `tv (t+1) <= (1 - δ) * tv t` with
`0 <= δ <= 1` and `tv 0 <= 1`, then `tv t <= (1 - δ) ^ t`. -/
theorem tv_le_pow_of_contraction {tv : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (hnn : ∀ t, 0 ≤ tv t) :
    ∀ t, tv t ≤ (1 - δ) ^ t := by
  intro t
  induction t with
  | zero => simpa using htv0
  | succ t ih =>
      calc tv (t + 1) ≤ (1 - δ) * tv t := hstep t
        _ ≤ (1 - δ) * (1 - δ) ^ t :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - δ) ^ (t + 1) := by rw [pow_succ']

/-- Accumulated error: the geometric sum of contraction factors is
at most `1 / δ` for `0 < δ <= 1`, uniformly in the horizon. -/
theorem sum_pow_le_inv {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 - δ) ^ t ≤ 1 / δ := by
  have hr : (0:ℝ) ≤ 1 - δ := by linarith
  have hmul : (∑ t ∈ Finset.range T, (1 - δ) ^ t) * δ
      = 1 - (1 - δ) ^ T := by
    calc (∑ t ∈ Finset.range T, (1 - δ) ^ t) * δ
        = -((∑ t ∈ Finset.range T, (1 - δ) ^ t) * ((1 - δ) - 1)) := by ring
      _ = -((1 - δ) ^ T - 1) := by rw [geom_sum_mul]
      _ = 1 - (1 - δ) ^ T := by ring
  have hpow : (0:ℝ) ≤ (1 - δ) ^ T := pow_nonneg hr T
  exact (le_div_iff₀ hδ0).mpr (by rw [hmul]; linarith)

/-- Accumulated TV bound: under per-step contraction, total TV over
any horizon is at most `1 / δ`. -/
theorem sum_tv_le_inv {tv : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (hnn : ∀ t, 0 ≤ tv t) (T : ℕ) :
    ∑ t ∈ Finset.range T, tv t ≤ 1 / δ := by
  calc ∑ t ∈ Finset.range T, tv t
      ≤ ∑ t ∈ Finset.range T, (1 - δ) ^ t :=
        Finset.sum_le_sum (fun t _ =>
          tv_le_pow_of_contraction hδ0.le hδ1 htv0 hstep hnn t)
    _ ≤ 1 / δ := sum_pow_le_inv hδ0 hδ1 T

end PhaseGuardContraction
