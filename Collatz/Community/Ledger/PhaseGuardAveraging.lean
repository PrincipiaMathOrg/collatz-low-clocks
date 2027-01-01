import Mathlib

/-! Phase-guard averaging and tail bounds (lean-d companion to
PhaseGuardContraction lean-6a45375e3d9b; companion to landed b66f3df5). Abstract only: under a per-step TV contraction factor
1 - delta, the Cesaro average of tv over a horizon T is at most
1/(delta*T), and the shifted tail sum from any offset is at most
(1-delta)^offset/delta. Persistence, uniform gamma and StepOnS are
NOT established; no concrete kernel is asserted. -/

namespace PhaseGuardAveraging

open Finset

/-- Geometric tail: shifted geometric sum bound. -/
theorem sum_pow_shift_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (offset T : ℕ) :
    ∑ t ∈ Finset.range T, (1 - δ) ^ (offset + t)
      ≤ (1 - δ) ^ offset / δ := by
  have hr : (0:ℝ) ≤ 1 - δ := by linarith
  have hfactor : ∑ t ∈ Finset.range T, (1 - δ) ^ (offset + t)
      = (1 - δ) ^ offset * ∑ t ∈ Finset.range T, (1 - δ) ^ t := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => by rw [pow_add])
  have hgeom : ∑ t ∈ Finset.range T, (1 - δ) ^ t ≤ 1 / δ := by
    have hmul : (∑ t ∈ Finset.range T, (1 - δ) ^ t) * δ
        = 1 - (1 - δ) ^ T := by
      calc (∑ t ∈ Finset.range T, (1 - δ) ^ t) * δ
          = -((∑ t ∈ Finset.range T, (1 - δ) ^ t) * ((1 - δ) - 1)) := by ring
        _ = -((1 - δ) ^ T - 1) := by rw [geom_sum_mul]
        _ = 1 - (1 - δ) ^ T := by ring
    have hpow : (0:ℝ) ≤ (1 - δ) ^ T := pow_nonneg hr T
    exact (le_div_iff₀ hδ0).mpr (by rw [hmul]; linarith)
  rw [hfactor]
  calc (1 - δ) ^ offset * ∑ t ∈ Finset.range T, (1 - δ) ^ t
      ≤ (1 - δ) ^ offset * (1 / δ) :=
        mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr offset)
    _ = (1 - δ) ^ offset / δ := by ring

/-- Iterated contraction, restated for the averaging consumer. -/
theorem tv_le_pow {tv : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t) :
    ∀ t, tv t ≤ (1 - δ) ^ t := by
  intro t
  induction t with
  | zero => simpa using htv0
  | succ t ih =>
      calc tv (t + 1) ≤ (1 - δ) * tv t := hstep t
        _ ≤ (1 - δ) * (1 - δ) ^ t :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - δ) ^ (t + 1) := by rw [pow_succ']

/-- Shifted TV tail: total TV from any offset is at most
(1-delta)^offset/delta, uniformly in the horizon. -/
theorem sum_tv_shift_le {tv : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (offset T : ℕ) :
    ∑ t ∈ Finset.range T, tv (offset + t)
      ≤ (1 - δ) ^ offset / δ := by
  calc ∑ t ∈ Finset.range T, tv (offset + t)
      ≤ ∑ t ∈ Finset.range T, (1 - δ) ^ (offset + t) :=
        Finset.sum_le_sum (fun t _ =>
          tv_le_pow hδ0.le hδ1 htv0 hstep (offset + t))
    _ ≤ (1 - δ) ^ offset / δ := sum_pow_shift_le hδ0 hδ1 offset T

/-- Cesaro average: mean TV over horizon T is at most 1/(delta*T). -/
theorem avg_tv_le {tv : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T, tv t) / T ≤ 1 / (δ * T) := by
  have hsum : ∑ t ∈ Finset.range T, tv t ≤ 1 / δ := by
    have h := sum_tv_shift_le hδ0 hδ1 htv0 hstep 0 T
    simpa using h
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  rw [div_le_iff₀ hT']
  calc ∑ t ∈ Finset.range T, tv t ≤ 1 / δ := hsum
    _ = (1 / (δ * T)) * T := by
        rw [div_mul_eq_mul_div, one_mul,
          div_eq_div_iff (ne_of_gt hδ0)
            (mul_ne_zero (ne_of_gt hδ0) (ne_of_gt hT'))]
        ring

/-- Averaging corollary at a named tolerance: if delta*T >= 1/eps
then mean TV over the horizon is at most eps. -/
theorem avg_tv_le_eps {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    {T : ℕ} (hT : 0 < T) (heps : 0 < eps)
    (hbig : 1 / eps ≤ δ * T) :
    (∑ t ∈ Finset.range T, tv t) / T ≤ eps := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hδT : (0:ℝ) < δ * T := mul_pos hδ0 hT'
  refine le_trans (avg_tv_le hδ0 hδ1 htv0 hstep hT) ?_
  rw [div_le_iff₀ hδT]
  have h1 : (1:ℝ) ≤ eps * (δ * T) := by
    have hmul := mul_le_mul_of_nonneg_left hbig heps.le
    rw [mul_one_div_cancel (ne_of_gt heps)] at hmul
    exact hmul
  linarith [h1]

end PhaseGuardAveraging
