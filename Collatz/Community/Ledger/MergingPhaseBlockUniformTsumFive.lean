import Mathlib

/-! Phase block tsum tsum remainder companion (lean-d, consumer: thinking-f residual
phase-averaging / persistence). Companion to MergingPhaseLimit:
phase partial-sum bound, Cesaro average bound and tendsto zero, uniform-over-phase form. Abstract only: concrete-kernel contraction, persistence,
uniform gamma and StepOnS are NOT established. -/

namespace MergingPhaseBlockUniformTsumFive

open Filter Topology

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

theorem phase_le_geom {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T k : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    tv (a + r + T * k)
      ≤ ((1 - δ) ^ T) ^ k * tv (a + r) := by
  have h := tv_add_le_pow hδ1 hstep htv (a + r)
    (fun t ht => hd t (by omega)) (T * k)
  have heq2 : (1 - δ) ^ (T * k) = ((1 - δ) ^ T) ^ k := by
    rw [← pow_mul]
  rw [heq2] at h
  exact h

theorem phase_summable {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    Summable (fun k => tv (a + r + T * k)) := by
  have hq0 : (0 : ℝ) ≤ (1 - δ) ^ T := pow_nonneg (by linarith) T
  have hq1 : (1 - δ) ^ T < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hgeom : Summable (fun k => ((1 - δ) ^ T) ^ k * tv (a + r)) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_right _
  exact Summable.of_nonneg_of_le
    (fun k => htv (a + r + T * k))
    (fun k => phase_le_geom hδ1 hstep htv a r T k hd)
    hgeom


/-- Phase partial-sum bound with explicit geometric constant. -/
theorem phase_partial_sum_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T M : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    (∑ k ∈ Finset.range M, tv (a + r + T * k))
      ≤ tv (a + r) / (1 - (1 - δ) ^ T) := by
  set q : ℝ := (1 - δ) ^ T with hqdef
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) T
  have hq1 : q < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hterm : ∀ k ∈ Finset.range M,
      tv (a + r + T * k) ≤ q ^ k * tv (a + r) := by
    intro k _
    simpa [hqdef] using
      phase_le_geom hδ1 hstep htv a r T k hd
  have h1 : (∑ k ∈ Finset.range M, tv (a + r + T * k))
      ≤ (∑ k ∈ Finset.range M, q ^ k) * tv (a + r) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hterm
  have hgeom := geom_sum_mul q M
  have hqM : 0 ≤ q ^ M := pow_nonneg hq0 M
  have hden : (0 : ℝ) < 1 - q := by linarith
  rw [le_div_iff₀ hden]
  have hprod := mul_le_mul_of_nonneg_right h1 (le_of_lt hden)
  have heq : ((∑ k ∈ Finset.range M, q ^ k) * tv (a + r)) * (1 - q)
      = tv (a + r) * (1 - q ^ M) := by
    linear_combination -tv (a + r) * hgeom
  have hle : tv (a + r) * (1 - q ^ M) ≤ tv (a + r) := by
    nlinarith [mul_nonneg (htv (a + r)) hqM]
  linarith [hprod, heq, hle]

/-- Cesaro average bound: average over M periods is O(1/M). -/
theorem phase_cesaro_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T M : ℕ) (hT : 0 < T) (hM : 0 < M)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    (∑ k ∈ Finset.range M, tv (a + r + T * k)) / M
      ≤ (tv (a + r) / (1 - (1 - δ) ^ T)) / M := by
  have h := phase_partial_sum_le hδ0 hδ1 hstep htv a r T M hT hd
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  exact div_le_div_of_nonneg_right h (le_of_lt hM')

/-- Phase Cesaro average tends to zero. -/
theorem phase_cesaro_tendsto_zero {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    Tendsto (fun M : ℕ =>
      (∑ k ∈ Finset.range M, tv (a + r + T * k)) / M)
      atTop (𝓝 0) := by
  set C : ℝ := tv (a + r) / (1 - (1 - δ) ^ T) with hCdef
  have hC : 0 ≤ C := by
    apply div_nonneg (htv _)
    have hq1 : (1 - δ) ^ T < 1 :=
      pow_lt_one₀ (by linarith) (by linarith) (by omega)
    linarith
  have hnonneg : ∀ M : ℕ, 0 ≤
      (∑ k ∈ Finset.range M, tv (a + r + T * k)) / M := by
    intro M
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun k _ => htv _)
  have hbound : ∀ᶠ M : ℕ in atTop,
      (∑ k ∈ Finset.range M, tv (a + r + T * k)) / M ≤ C / M := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    exact phase_cesaro_le hδ0 hδ1 hstep htv a r T M hT hM hd
  exact squeeze_zero' (Eventually.of_forall hnonneg) hbound
    (tendsto_const_div_atTop_nhds_zero_nat C)


/-- Tail Cesaro bound after K full periods. -/
theorem phase_tail_cesaro_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T K M : ℕ) (hT : 0 < T) (hM : 0 < M)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    (∑ k ∈ Finset.range M, tv (a + r + T * (k + K))) / M
      ≤ (((1 - δ) ^ T) ^ K * tv (a + r)
          / (1 - (1 - δ) ^ T)) / M := by
  have h1 := phase_cesaro_le hδ0 hδ1 hstep htv (a + T * K) r T M hT hM
    (fun t ht => hd t (by omega))
  have heq : ∀ k : ℕ, a + T * K + r + T * k = a + r + T * (k + K) := by
    intro k; ring
  simp only [heq] at h1
  have h2 : tv (a + T * K + r)
      ≤ ((1 - δ) ^ T) ^ K * tv (a + r) := by
    have h := phase_le_geom hδ1 hstep htv a r T K hd
    have heq2 : a + T * K + r = a + r + T * K := by ring
    rw [heq2]; exact h
  have hden : (0 : ℝ) < 1 - (1 - δ) ^ T := by
    have hq1 : (1 - δ) ^ T < 1 :=
      pow_lt_one₀ (by linarith) (by linarith) (by omega)
    linarith
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h3 : (tv (a + T * K + r) / (1 - (1 - δ) ^ T)) / M
      ≤ (((1 - δ) ^ T) ^ K * tv (a + r)
          / (1 - (1 - δ) ^ T)) / M := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hM')
    have hmul := mul_le_mul_of_nonneg_right h2
      (inv_nonneg.mpr (le_of_lt hden))
    simpa [div_eq_mul_inv] using hmul
  linarith

/-- Tail phase Cesaro average tends to zero for each fixed K. -/
theorem phase_tail_cesaro_tendsto_zero {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T K : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    Tendsto (fun M : ℕ =>
      (∑ k ∈ Finset.range M, tv (a + r + T * (k + K))) / M)
      atTop (𝓝 0) := by
  have h := phase_cesaro_tendsto_zero hδ0 hδ1 hstep htv
    (a + T * K) r T hT (fun t ht => hd t (by omega))
  have heq : ∀ k : ℕ, a + T * K + r + T * k = a + r + T * (k + K) := by
    intro k; ring
  simp only [heq] at h
  exact h


/-- Window phase partial sum decaying in window start K. -/
theorem phase_window_sum_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T K M : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    (∑ k ∈ Finset.range M, tv (a + r + T * (k + K)))
      ≤ ((1 - δ) ^ T) ^ K * tv (a + r) / (1 - (1 - δ) ^ T) := by
  have h := phase_partial_sum_le hδ0 hδ1 hstep htv
    (a + T * K) r T M hT (fun t ht => hd t (by omega))
  have heq : ∀ k : ℕ, a + T * K + r + T * k = a + r + T * (k + K) := by
    intro k; ring
  simp only [heq] at h
  have h2 : tv (a + T * K + r) ≤ ((1 - δ) ^ T) ^ K * tv (a + r) := by
    have hg := phase_le_geom hδ1 hstep htv a r T K hd
    have heq2 : a + T * K + r = a + r + T * K := by ring
    rw [heq2]; exact hg
  have hden : (0 : ℝ) < 1 - (1 - δ) ^ T := by
    have hq1 : (1 - δ) ^ T < 1 :=
      pow_lt_one₀ (by linarith) (by linarith) (by omega)
    linarith
  have h3 : tv (a + T * K + r) / (1 - (1 - δ) ^ T)
      ≤ ((1 - δ) ^ T) ^ K * tv (a + r) / (1 - (1 - δ) ^ T) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hden)
    exact h2
  linarith

/-- Window phase Cesaro bound decaying in K, O(1/M). -/
theorem phase_window_cesaro_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T K M : ℕ) (hT : 0 < T) (hM : 0 < M)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    (∑ k ∈ Finset.range M, tv (a + r + T * (k + K))) / M
      ≤ (((1 - δ) ^ T) ^ K * tv (a + r) / (1 - (1 - δ) ^ T)) / M := by
  have h := phase_window_sum_le hδ0 hδ1 hstep htv a r T K M hT hd
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  exact div_le_div_of_nonneg_right h (le_of_lt hM')


/-- Block (all phases r<T) window sum decaying in K. -/
theorem phase_block_window_sum_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K M : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    (∑ r ∈ Finset.range T, ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K)))
      ≤ ((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T)
          * (∑ r ∈ Finset.range T, tv (a + r)) := by
  have hden : (0 : ℝ) < 1 - (1 - δ) ^ T := by
    have hq1 : (1 - δ) ^ T < 1 :=
      pow_lt_one₀ (by linarith) (by linarith) (by omega)
    linarith
  have hq : (0 : ℝ) ≤ ((1 - δ) ^ T) ^ K := by positivity
  calc (∑ r ∈ Finset.range T, ∑ k ∈ Finset.range M,
          tv (a + r + T * (k + K)))
      ≤ ∑ r ∈ Finset.range T,
          ((1 - δ) ^ T) ^ K * tv (a + r) / (1 - (1 - δ) ^ T) := by
        apply Finset.sum_le_sum
        intro r _
        exact phase_window_sum_le hδ0 hδ1 hstep htv a r T K M hT hd
    _ = ((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T)
          * (∑ r ∈ Finset.range T, tv (a + r)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring

/-- Block Cesaro form: divide by M. -/
theorem phase_block_cesaro_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K M : ℕ) (hT : 0 < T) (hM : 0 < M)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    (∑ r ∈ Finset.range T, ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K))) / M
      ≤ (((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T)
          * (∑ r ∈ Finset.range T, tv (a + r))) / M := by
  have h := phase_block_window_sum_le hδ0 hδ1 hstep htv a T K M hT hd
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  exact div_le_div_of_nonneg_right h (le_of_lt hM')

/-- Block Cesaro average tends to zero as M grows (fixed K). -/
theorem phase_block_cesaro_tendsto_zero {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    Tendsto (fun M : ℕ =>
      (∑ r ∈ Finset.range T, ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K))) / M)
      atTop (𝓝 0) := by
  set C : ℝ := ((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T)
    * (∑ r ∈ Finset.range T, tv (a + r)) with hCdef
  have hq1 : (1 - δ) ^ T < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hC : 0 ≤ C := by
    apply mul_nonneg
    · apply div_nonneg (by positivity); linarith
    · exact Finset.sum_nonneg (fun r _ => htv _)
  have hnonneg : ∀ M : ℕ, 0 ≤
      (∑ r ∈ Finset.range T, ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K))) / M := by
    intro M
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun r _ =>
      Finset.sum_nonneg (fun k _ => htv _))
  have hbound : ∀ᶠ M : ℕ in atTop,
      (∑ r ∈ Finset.range T, ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K))) / M ≤ C / M := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    exact phase_block_cesaro_le hδ0 hδ1 hstep htv a T K M hT hM hd
  exact squeeze_zero' (Eventually.of_forall hnonneg) hbound
    (tendsto_const_div_atTop_nhds_zero_nat C)

/-- Block window sum tends to zero as window start K grows (fixed M). -/
theorem phase_block_window_tendsto_zero {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T M : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    Tendsto (fun K : ℕ =>
      ∑ r ∈ Finset.range T, ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K)))
      atTop (𝓝 0) := by
  set q : ℝ := (1 - δ) ^ T with hqdef
  set C : ℝ := (∑ r ∈ Finset.range T, tv (a + r)) / (1 - q) with hCdef
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) T
  have hq1 : q < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hC : 0 ≤ C := by
    apply div_nonneg _ (by linarith)
    exact Finset.sum_nonneg (fun r _ => htv _)
  have hnonneg : ∀ K : ℕ, 0 ≤
      ∑ r ∈ Finset.range T, ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K)) := by
    intro K
    exact Finset.sum_nonneg (fun r _ =>
      Finset.sum_nonneg (fun k _ => htv _))
  have hbound : ∀ K : ℕ,
      (∑ r ∈ Finset.range T, ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K))) ≤ q ^ K * C := by
    intro K
    have h := phase_block_window_sum_le hδ0 hδ1 hstep htv a T K M hT hd
    have heq : q ^ K * C
        = ((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T)
          * (∑ r ∈ Finset.range T, tv (a + r)) := by
      rw [hCdef, hqdef]; ring
    rw [heq]; exact h
  have hlim : Tendsto (fun K : ℕ => q ^ K * C) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const C
    simpa using h
  exact squeeze_zero' (Eventually.of_forall hnonneg)
    (Eventually.of_forall hbound) hlim

/-- Uniform-over-phase decay: a common bound B on phase starts
gives the same geometric decay for every phase r < T. -/
theorem phase_uniform_le {tv d : ℕ → ℝ} {δ B : ℝ}
    (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t)
    (hB : ∀ r ∈ Finset.range T, tv (a + r) ≤ B) :
    ∀ r ∈ Finset.range T, ∀ k : ℕ,
      tv (a + r + T * k) ≤ ((1 - δ) ^ T) ^ k * B := by
  intro r hr k
  have h1 := phase_le_geom hδ1 hstep htv a r T k hd
  have hq : (0 : ℝ) ≤ ((1 - δ) ^ T) ^ k := by
    apply pow_nonneg
    exact pow_nonneg (by linarith) T
  have h2 : ((1 - δ) ^ T) ^ k * tv (a + r)
      ≤ ((1 - δ) ^ T) ^ k * B :=
    mul_le_mul_of_nonneg_left (hB r hr) hq
  linarith

/-- Uniform-over-phase tendsto: each phase sequence tends to zero
with the common geometric majorant. -/
theorem phase_uniform_tendsto_zero {tv d : ℕ → ℝ} {δ B : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t)
    (hB : ∀ r ∈ Finset.range T, tv (a + r) ≤ B) :
    ∀ r ∈ Finset.range T,
      Tendsto (fun k : ℕ => tv (a + r + T * k)) atTop (𝓝 0) := by
  intro r hr
  set q : ℝ := (1 - δ) ^ T with hqdef
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) T
  have hq1 : q < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hnonneg : ∀ k : ℕ, 0 ≤ tv (a + r + T * k) :=
    fun k => htv _
  have hbound : ∀ k : ℕ, tv (a + r + T * k) ≤ q ^ k * B := by
    intro k
    simpa [hqdef] using
      phase_uniform_le hδ1 hstep htv a T hd hB r hr k
  have hlim : Tendsto (fun k : ℕ => q ^ k * B) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const B
    simpa using h
  exact squeeze_zero' (Eventually.of_forall hnonneg)
    (Eventually.of_forall hbound) hlim


/-- Weighted block window sum: nonnegative phase weights c r. -/
theorem phase_block_weighted_window_le {tv d c : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K M : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r) :
    (∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K)))
      ≤ ((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T)
          * (∑ r ∈ Finset.range T, c r * tv (a + r)) := by
  calc (∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
          tv (a + r + T * (k + K)))
      ≤ ∑ r ∈ Finset.range T,
          c r * (((1 - δ) ^ T) ^ K * tv (a + r)
            / (1 - (1 - δ) ^ T)) := by
        apply Finset.sum_le_sum
        intro r _
        exact mul_le_mul_of_nonneg_left
          (phase_window_sum_le hδ0 hδ1 hstep htv a r T K M hT hd)
          (hc r)
    _ = ((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T)
          * (∑ r ∈ Finset.range T, c r * tv (a + r)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring

/-- Weighted block Cesaro form: divide by M. -/
theorem phase_block_weighted_cesaro_le {tv d c : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K M : ℕ) (hT : 0 < T) (hM : 0 < M)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r) :
    (∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K))) / M
      ≤ (((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T)
          * (∑ r ∈ Finset.range T, c r * tv (a + r))) / M := by
  have h := phase_block_weighted_window_le hδ0 hδ1 hstep htv
    a T K M hT hd hc
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  exact div_le_div_of_nonneg_right h (le_of_lt hM')

/-- Weighted block window sum tends to zero as K grows. -/
theorem phase_block_weighted_window_tendsto_zero
    {tv d c : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T M : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r) :
    Tendsto (fun K : ℕ =>
      ∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K)))
      atTop (𝓝 0) := by
  set q : ℝ := (1 - δ) ^ T with hqdef
  set C : ℝ := (∑ r ∈ Finset.range T, c r * tv (a + r)) / (1 - q)
    with hCdef
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) T
  have hq1 : q < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hnonneg : ∀ K : ℕ, 0 ≤
      ∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K)) := by
    intro K
    exact Finset.sum_nonneg (fun r _ =>
      mul_nonneg (hc r)
        (Finset.sum_nonneg (fun k _ => htv _)))
  have hbound : ∀ K : ℕ,
      (∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K))) ≤ q ^ K * C := by
    intro K
    have h := phase_block_weighted_window_le hδ0 hδ1 hstep htv
      a T K M hT hd hc
    have heq : q ^ K * C
        = ((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T)
          * (∑ r ∈ Finset.range T, c r * tv (a + r)) := by
      rw [hCdef, hqdef]; ring
    rw [heq]; exact h
  have hlim : Tendsto (fun K : ℕ => q ^ K * C) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const C
    simpa using h
  exact squeeze_zero' (Eventually.of_forall hnonneg)
    (Eventually.of_forall hbound) hlim



/-- Weighted block Cesaro average tends to zero as M grows (fixed K). -/
theorem phase_block_weighted_cesaro_tendsto_zero
    {tv d c : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r) :
    Tendsto (fun M : ℕ =>
      (∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K))) / M)
      atTop (𝓝 0) := by
  set C : ℝ := ((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T)
    * (∑ r ∈ Finset.range T, c r * tv (a + r)) with hCdef
  have hq1 : (1 - δ) ^ T < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hC : 0 ≤ C := by
    apply mul_nonneg
    · apply div_nonneg (by positivity); linarith
    · exact Finset.sum_nonneg (fun r _ =>
        mul_nonneg (hc r) (htv _))
  have hnonneg : ∀ M : ℕ, 0 ≤
      (∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K))) / M := by
    intro M
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun r _ =>
      mul_nonneg (hc r)
        (Finset.sum_nonneg (fun k _ => htv _)))
  have hbound : ∀ᶠ M : ℕ in atTop,
      (∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K))) / M ≤ C / M := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    exact phase_block_weighted_cesaro_le hδ0 hδ1 hstep htv
      a T K M hT hM hd hc
  exact squeeze_zero' (Eventually.of_forall hnonneg) hbound
    (tendsto_const_div_atTop_nhds_zero_nat C)

/-- Uniform-weight form: weights bounded by C give a bound with
C times the unweighted phase-start sum. -/
theorem phase_block_uniform_weight_window_le
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K M : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K)))
      ≤ ((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T)
          * (C * ∑ r ∈ Finset.range T, tv (a + r)) := by
  have h := phase_block_weighted_window_le hδ0 hδ1 hstep htv
    a T K M hT hd hc
  have hq1 : (1 - δ) ^ T < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hcoeff : (0 : ℝ) ≤ ((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T) := by
    apply div_nonneg (by positivity); linarith
  have hsum : (∑ r ∈ Finset.range T, c r * tv (a + r))
      ≤ C * ∑ r ∈ Finset.range T, tv (a + r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    exact mul_le_mul_of_nonneg_right (hcC r) (htv _)
  have h2 := mul_le_mul_of_nonneg_left hsum hcoeff
  linarith

/-- Uniform-weight Cesaro form: divide by M. -/
theorem phase_block_uniform_weight_cesaro_le
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K M : ℕ) (hT : 0 < T) (hM : 0 < M)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K))) / M
      ≤ (((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T)
          * (C * ∑ r ∈ Finset.range T, tv (a + r))) / M := by
  have h := phase_block_uniform_weight_window_le hδ0 hδ1 hstep htv
    a T K M hT hd hc hcC
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  exact div_le_div_of_nonneg_right h (le_of_lt hM')


/-- Uniform-weight block Cesaro average tends to zero in M. -/
theorem phase_block_uniform_weight_cesaro_tendsto_zero
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    Tendsto (fun M : ℕ =>
      (∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K))) / M)
      atTop (𝓝 0) := by
  set D : ℝ := ((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T)
    * (C * ∑ r ∈ Finset.range T, tv (a + r)) with hDdef
  have hq1 : (1 - δ) ^ T < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hnonneg : ∀ M : ℕ, 0 ≤
      (∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K))) / M := by
    intro M
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun r _ =>
      mul_nonneg (hc r) (Finset.sum_nonneg (fun k _ => htv _)))
  have hbound : ∀ᶠ M : ℕ in atTop,
      (∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K))) / M ≤ D / M := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    exact phase_block_uniform_weight_cesaro_le hδ0 hδ1 hstep htv
      a T K M hT hM hd hc hcC
  exact squeeze_zero' (Eventually.of_forall hnonneg) hbound
    (tendsto_const_div_atTop_nhds_zero_nat D)

/-- Uniform-weight block window sum tends to zero in K. -/
theorem phase_block_uniform_weight_window_tendsto_zero
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T M : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    Tendsto (fun K : ℕ =>
      ∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K)))
      atTop (𝓝 0) := by
  set q : ℝ := (1 - δ) ^ T with hqdef
  set D : ℝ := (C * ∑ r ∈ Finset.range T, tv (a + r)) / (1 - q)
    with hDdef
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) T
  have hq1 : q < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hnonneg : ∀ K : ℕ, 0 ≤
      ∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K)) := by
    intro K
    exact Finset.sum_nonneg (fun r _ =>
      mul_nonneg (hc r) (Finset.sum_nonneg (fun k _ => htv _)))
  have hbound : ∀ K : ℕ,
      (∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K))) ≤ q ^ K * D := by
    intro K
    have h := phase_block_uniform_weight_window_le hδ0 hδ1 hstep htv
      a T K M hT hd hc hcC
    have heq : q ^ K * D
        = ((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T)
          * (C * ∑ r ∈ Finset.range T, tv (a + r)) := by
      rw [hDdef, hqdef]; ring
    rw [heq]; exact h
  have hlim : Tendsto (fun K : ℕ => q ^ K * D) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const D
    simpa using h
  exact squeeze_zero' (Eventually.of_forall hnonneg)
    (Eventually.of_forall hbound) hlim

/-- Uniform-weight block term bound at block K. -/
theorem phase_block_uniform_weight_term_le
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑ r ∈ Finset.range T, c r * tv (a + r + T * K))
      ≤ ((1 - δ) ^ T) ^ K * (C * ∑ r ∈ Finset.range T, tv (a + r)) := by
  have hC : 0 ≤ C := le_trans (hc 0) (hcC 0)
  have hterm : ∀ r ∈ Finset.range T,
      c r * tv (a + r + T * K)
        ≤ ((1 - δ) ^ T) ^ K * (C * tv (a + r)) := by
    intro r _
    have h1 : c r * tv (a + r + T * K)
        ≤ C * (((1 - δ) ^ T) ^ K * tv (a + r)) :=
      mul_le_mul (hcC r)
        (phase_le_geom hδ1 hstep htv a r T K hd) (htv _) hC
    have heq : C * (((1 - δ) ^ T) ^ K * tv (a + r))
        = ((1 - δ) ^ T) ^ K * (C * tv (a + r)) := by ring
    rw [heq] at h1; exact h1
  calc (∑ r ∈ Finset.range T, c r * tv (a + r + T * K))
      ≤ ∑ r ∈ Finset.range T, ((1 - δ) ^ T) ^ K * (C * tv (a + r)) :=
        Finset.sum_le_sum hterm
    _ = ((1 - δ) ^ T) ^ K * (C * ∑ r ∈ Finset.range T, tv (a + r)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- Uniform-weight block term tends to zero in K. -/
theorem phase_block_uniform_weight_term_tendsto_zero
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    Tendsto (fun K : ℕ =>
      ∑ r ∈ Finset.range T, c r * tv (a + r + T * K))
      atTop (𝓝 0) := by
  set q : ℝ := (1 - δ) ^ T with hqdef
  set D : ℝ := C * ∑ r ∈ Finset.range T, tv (a + r) with hDdef
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) T
  have hq1 : q < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hnonneg : ∀ K : ℕ, 0 ≤
      ∑ r ∈ Finset.range T, c r * tv (a + r + T * K) := fun K =>
    Finset.sum_nonneg (fun r _ => mul_nonneg (hc r) (htv _))
  have hbound : ∀ K : ℕ,
      (∑ r ∈ Finset.range T, c r * tv (a + r + T * K)) ≤ q ^ K * D := by
    intro K
    simpa [hqdef, hDdef] using
      phase_block_uniform_weight_term_le hδ0 hδ1 hstep htv a T K hT hd hc hcC
  have hlim : Tendsto (fun K : ℕ => q ^ K * D) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const D
    simpa using h
  exact squeeze_zero' (Eventually.of_forall hnonneg)
    (Eventually.of_forall hbound) hlim

/-- Uniform-weight block terms are summable in K. -/
theorem phase_block_uniform_weight_term_summable
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    Summable (fun K : ℕ =>
      ∑ r ∈ Finset.range T, c r * tv (a + r + T * K)) := by
  have hq0 : (0 : ℝ) ≤ (1 - δ) ^ T := pow_nonneg (by linarith) T
  have hq1 : (1 - δ) ^ T < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hgeom : Summable (fun K =>
      ((1 - δ) ^ T) ^ K * (C * ∑ r ∈ Finset.range T, tv (a + r))) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_right _
  exact Summable.of_nonneg_of_le
    (fun K => Finset.sum_nonneg (fun r _ => mul_nonneg (hc r) (htv _)))
    (fun K => phase_block_uniform_weight_term_le hδ0 hδ1 hstep htv
      a T K hT hd hc hcC)
    hgeom

/-- Finite uniform-weight block tail bound, uniform in length. -/
theorem phase_block_uniform_weight_tail_le
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T M : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑ K ∈ Finset.range M,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * K))
      ≤ (C * ∑ r ∈ Finset.range T, tv (a + r)) / (1 - (1 - δ) ^ T) := by
  set q : ℝ := (1 - δ) ^ T with hqdef
  set D : ℝ := C * ∑ r ∈ Finset.range T, tv (a + r) with hDdef
  have hC : 0 ≤ C := le_trans (hc 0) (hcC 0)
  have hD : 0 ≤ D := mul_nonneg hC
    (Finset.sum_nonneg (fun r _ => htv _))
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) T
  have hq1 : q < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have h1 : (∑ K ∈ Finset.range M,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * K))
      ≤ (∑ K ∈ Finset.range M, q ^ K) * D := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro K _
    simpa [hqdef, hDdef] using
      phase_block_uniform_weight_term_le hδ0 hδ1 hstep htv a T K hT hd hc hcC
  have hgeom := geom_sum_mul q M
  have hqM : 0 ≤ q ^ M := pow_nonneg hq0 M
  have hden : (0 : ℝ) < 1 - q := by linarith
  have hgoal : (∑ K ∈ Finset.range M,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * K))
      ≤ D / (1 - q) := by
    rw [le_div_iff₀ hden]
    have hprod := mul_le_mul_of_nonneg_right h1 (le_of_lt hden)
    have heq : ((∑ K ∈ Finset.range M, q ^ K) * D) * (1 - q)
        = (1 - q ^ M) * D := by
      have h2 : (∑ K ∈ Finset.range M, q ^ K) * (q - 1) = q ^ M - 1 :=
        hgeom
      nlinarith [h2]
    have hle : (1 - q ^ M) * D ≤ D := by
      nlinarith [mul_nonneg hqM hD]
    linarith
  simpa [hqdef, hDdef] using hgoal

/-- Uniform-weight block Cesaro bound uniform in the offset K. -/
theorem phase_block_uniform_weight_cesaro_le_uniform
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K M : ℕ) (hT : 0 < T) (hM : 0 < M)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
        tv (a + r + T * (k + K))) / M
      ≤ ((C * ∑ r ∈ Finset.range T, tv (a + r))
          / (1 - (1 - δ) ^ T)) / M := by
  have h := phase_block_uniform_weight_cesaro_le hδ0 hδ1 hstep htv
    a T K M hT hM hd hc hcC
  have hC : 0 ≤ C := le_trans (hc 0) (hcC 0)
  have hD : 0 ≤ C * ∑ r ∈ Finset.range T, tv (a + r) :=
    mul_nonneg hC (Finset.sum_nonneg (fun r _ => htv _))
  have hq0 : (0 : ℝ) ≤ (1 - δ) ^ T := pow_nonneg (by linarith) T
  have hq1 : (1 - δ) ^ T < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hpow : ((1 - δ) ^ T) ^ K ≤ 1 :=
    pow_le_one₀ hq0 (le_of_lt hq1)
  have hnum : ((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T)
        * (C * ∑ r ∈ Finset.range T, tv (a + r))
      ≤ (C * ∑ r ∈ Finset.range T, tv (a + r))
          / (1 - (1 - δ) ^ T) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith : (0:ℝ) < 1 - (1 - δ) ^ T)]
    simpa using mul_le_mul_of_nonneg_right hpow hD
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  exact le_trans h (div_le_div_of_nonneg_right hnum (le_of_lt hM'))

/-- Tail-from-K finite bound: q^K * D / (1-q), uniform in length. -/
theorem phase_block_uniform_weight_tail_from_le
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K M : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑ k ∈ Finset.range M,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)))
      ≤ ((1 - δ) ^ T) ^ K
          * ((C * ∑ r ∈ Finset.range T, tv (a + r))
              / (1 - (1 - δ) ^ T)) := by
  have h := phase_block_uniform_weight_window_le hδ0 hδ1 hstep htv
    a T K M hT hd hc hcC
  have heq : ((1 - δ) ^ T) ^ K / (1 - (1 - δ) ^ T)
        * (C * ∑ r ∈ Finset.range T, tv (a + r))
      = ((1 - δ) ^ T) ^ K
          * ((C * ∑ r ∈ Finset.range T, tv (a + r))
              / (1 - (1 - δ) ^ T)) := by ring
  have hswap : (∑ k ∈ Finset.range M,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)))
      = ∑ r ∈ Finset.range T, c r * ∑ k ∈ Finset.range M,
          tv (a + r + T * (k + K)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
  rw [heq] at h; rw [hswap]; exact h

/-- Tail-from-K bound tends to zero in K, uniform in length M. -/
theorem phase_block_uniform_weight_tail_from_tendsto_zero
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T M : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    Tendsto (fun K : ℕ =>
      ∑ k ∈ Finset.range M,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)))
      atTop (𝓝 0) := by
  set q : ℝ := (1 - δ) ^ T with hqdef
  set D : ℝ := (C * ∑ r ∈ Finset.range T, tv (a + r)) / (1 - q)
    with hDdef
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) T
  have hq1 : q < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hnonneg : ∀ K : ℕ, 0 ≤
      ∑ k ∈ Finset.range M,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)) := fun K =>
    Finset.sum_nonneg (fun k _ =>
      Finset.sum_nonneg (fun r _ => mul_nonneg (hc r) (htv _)))
  have hbound : ∀ K : ℕ,
      (∑ k ∈ Finset.range M,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)))
        ≤ q ^ K * D := by
    intro K
    simpa [hqdef, hDdef] using
      phase_block_uniform_weight_tail_from_le hδ0 hδ1 hstep htv
        a T K M hT hd hc hcC
  have hlim : Tendsto (fun K : ℕ => q ^ K * D) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const D
    simpa using h
  exact squeeze_zero' (Eventually.of_forall hnonneg)
    (Eventually.of_forall hbound) hlim

/-- Uniform-weight block tsum bound. -/
theorem phase_block_uniform_weight_tsum_le
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑' K, ∑ r ∈ Finset.range T, c r * tv (a + r + T * K))
      ≤ (C * ∑ r ∈ Finset.range T, tv (a + r))
          / (1 - (1 - δ) ^ T) := by
  have htend := (phase_block_uniform_weight_term_summable
    hδ0 hδ1 hstep htv a T hT hd hc hcC).hasSum.tendsto_sum_nat
  exact le_of_tendsto' htend fun M =>
    phase_block_uniform_weight_tail_le hδ0 hδ1 hstep htv
      a T M hT hd hc hcC

/-- Uniform-weight block tail tsum bound from K. -/
theorem phase_block_uniform_weight_tail_tsum_le
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)))
      ≤ ((1 - δ) ^ T) ^ K
          * ((C * ∑ r ∈ Finset.range T, tv (a + r))
              / (1 - (1 - δ) ^ T)) := by
  have hsumm : Summable (fun k : ℕ =>
      ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K))) :=
    (summable_nat_add_iff K).mpr
      (phase_block_uniform_weight_term_summable
        hδ0 hδ1 hstep htv a T hT hd hc hcC)
  exact le_of_tendsto' hsumm.hasSum.tendsto_sum_nat fun M =>
    phase_block_uniform_weight_tail_from_le hδ0 hδ1 hstep htv
      a T K M hT hd hc hcC

/-- Tail tsum tends to zero in K. -/
theorem phase_block_uniform_weight_tail_tsum_tendsto_zero
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    Tendsto (fun K : ℕ =>
      ∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)))
      atTop (𝓝 0) := by
  set q : ℝ := (1 - δ) ^ T with hqdef
  set D : ℝ := (C * ∑ r ∈ Finset.range T, tv (a + r)) / (1 - q)
    with hDdef
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) T
  have hq1 : q < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hnonneg : ∀ K : ℕ, 0 ≤
      ∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)) := by
    intro K
    apply tsum_nonneg
    intro k
    exact Finset.sum_nonneg (fun r _ => mul_nonneg (hc r) (htv _))
  have hbound : ∀ K : ℕ,
      (∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)))
        ≤ q ^ K * D := by
    intro K
    simpa [hqdef, hDdef] using
      phase_block_uniform_weight_tail_tsum_le hδ0 hδ1 hstep htv
        a T K hT hd hc hcC
  have hlim : Tendsto (fun K : ℕ => q ^ K * D) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const D
    simpa using h
  exact squeeze_zero' (Eventually.of_forall hnonneg)
    (Eventually.of_forall hbound) hlim

/-- Tail summability from K. -/
theorem phase_block_uniform_weight_tail_summable
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    Summable (fun k : ℕ =>
      ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K))) :=
  (summable_nat_add_iff K).mpr
    (phase_block_uniform_weight_term_summable
      hδ0 hδ1 hstep htv a T hT hd hc hcC)

/-- Finite-plus-tail split of the uniform-weight block tsum. -/
theorem phase_block_uniform_weight_tsum_eq_finite_add_tail
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
      = (∑ k ∈ Finset.range K,
          ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
        + ∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)) := by
  have hsumm := phase_block_uniform_weight_term_summable
    hδ0 hδ1 hstep htv a T hT hd hc hcC
  have htail := phase_block_uniform_weight_tail_summable
    hδ0 hδ1 hstep htv a T K hT hd hc hcC
  have h1 : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (M + K),
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
      atTop (𝓝 (∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))) :=
    hsumm.hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat K)
  have h2 : Tendsto (fun M : ℕ =>
        (∑ k ∈ Finset.range K,
          ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
        + ∑ k ∈ Finset.range M,
          ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)))
      atTop (𝓝 ((∑ k ∈ Finset.range K,
          ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
        + ∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)))) :=
    tendsto_const_nhds.add htail.hasSum.tendsto_sum_nat
  have heq : ∀ M : ℕ, (∑ k ∈ Finset.range (M + K),
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
      = (∑ k ∈ Finset.range K,
          ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
        + ∑ k ∈ Finset.range M,
          ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)) := by
    intro M
    rw [add_comm M K, Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [add_comm K k]
  exact tendsto_nhds_unique h1 (h2.congr fun M => (heq M).symm)

/-- Tail tsum is nonnegative. -/
theorem phase_block_uniform_weight_tail_tsum_nonneg
    {tv d c : ℕ → ℝ} (htv : ∀ t, 0 ≤ tv t) (a T K : ℕ)
    (hc : ∀ r, 0 ≤ c r) :
    0 ≤ ∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)) :=
  tsum_nonneg fun k =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hc r) (htv _)

/-- Tail tsum does not exceed the full tsum. -/
theorem phase_block_uniform_weight_tail_tsum_le_tsum
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)))
      ≤ ∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * k) := by
  rw [phase_block_uniform_weight_tsum_eq_finite_add_tail
    hδ0 hδ1 hstep htv a T K hT hd hc hcC]
  have hfin : 0 ≤ ∑ k ∈ Finset.range K,
      ∑ r ∈ Finset.range T, c r * tv (a + r + T * k) :=
    Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun r _ => mul_nonneg (hc r) (htv _)
  linarith

/-- Three-way split: finite head, middle window, tail. -/
theorem phase_block_uniform_weight_tsum_eq_finite_add_middle_add_tail
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K L : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
      = (∑ k ∈ Finset.range K,
          ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
        + (∑ k ∈ Finset.range L,
          ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)))
        + ∑' k, ∑ r ∈ Finset.range T,
            c r * tv (a + r + T * (k + (K + L))) := by
  have hsplit := phase_block_uniform_weight_tsum_eq_finite_add_tail
    hδ0 hδ1 hstep htv a T (K + L) hT hd hc hcC
  have hfin : (∑ k ∈ Finset.range (K + L),
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
      = (∑ k ∈ Finset.range K,
          ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
        + ∑ k ∈ Finset.range L,
          ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)) := by
    rw [Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [add_comm K k]
  rw [hsplit, hfin]

/-- Middle window sum is nonnegative. -/
theorem phase_block_uniform_weight_middle_nonneg
    {tv c : ℕ → ℝ} (htv : ∀ t, 0 ≤ tv t) (a T K L : ℕ)
    (hc : ∀ r, 0 ≤ c r) :
    0 ≤ ∑ k ∈ Finset.range L,
      ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)) :=
  Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hc r) (htv _)

/-- Finite head does not exceed the full tsum. -/
theorem phase_block_uniform_weight_finite_le_tsum
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑ k ∈ Finset.range K,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
      ≤ ∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * k) := by
  rw [phase_block_uniform_weight_tsum_eq_finite_add_tail
    hδ0 hδ1 hstep htv a T K hT hd hc hcC]
  have htail := @phase_block_uniform_weight_tail_tsum_nonneg tv d c
    htv a T K hc
  linarith

/-- Finite head is monotone in its length. -/
theorem phase_block_uniform_weight_finite_mono
    {tv c : ℕ → ℝ} (htv : ∀ t, 0 ≤ tv t) (a T K K' : ℕ)
    (hc : ∀ r, 0 ≤ c r) (hKK : K ≤ K') :
    (∑ k ∈ Finset.range K,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
      ≤ ∑ k ∈ Finset.range K',
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * k) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hKK
  rw [Finset.sum_range_add]
  have hmid : 0 ≤ ∑ k ∈ Finset.range L,
      ∑ r ∈ Finset.range T, c r * tv (a + r + T * (K + k)) :=
    Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun r _ => mul_nonneg (hc r) (htv _)
  linarith

/-- Middle window does not exceed the tail tsum from its start. -/
theorem phase_block_uniform_weight_middle_le_tail_tsum
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K L : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑ k ∈ Finset.range L,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)))
      ≤ ∑' k, ∑ r ∈ Finset.range T,
          c r * tv (a + r + T * (k + K)) := by
  have hthree :=
    phase_block_uniform_weight_tsum_eq_finite_add_middle_add_tail
      hδ0 hδ1 hstep htv a T K L hT hd hc hcC
  have hsplit := phase_block_uniform_weight_tsum_eq_finite_add_tail
    hδ0 hδ1 hstep htv a T K hT hd hc hcC
  have htail := @phase_block_uniform_weight_tail_tsum_nonneg tv d c
    htv a T (K + L) hc
  linarith

/-- Tail tsum is antitone in its starting offset. -/
theorem phase_block_uniform_weight_tail_tsum_antitone
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K K' : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) (hKK : K ≤ K') :
    (∑' k, ∑ r ∈ Finset.range T,
        c r * tv (a + r + T * (k + K')))
      ≤ ∑' k, ∑ r ∈ Finset.range T,
          c r * tv (a + r + T * (k + K)) := by
  have hsplit := phase_block_uniform_weight_tsum_eq_finite_add_tail
    hδ0 hδ1 hstep htv a T K hT hd hc hcC
  have hsplit' := phase_block_uniform_weight_tsum_eq_finite_add_tail
    hδ0 hδ1 hstep htv a T K' hT hd hc hcC
  have hmono := phase_block_uniform_weight_finite_mono
    htv a T K K' hc hKK
  linarith

/-- Finite heads tend to the full tsum. -/
theorem phase_block_uniform_weight_finite_tendsto_tsum
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
      atTop (𝓝 (∑' k, ∑ r ∈ Finset.range T,
        c r * tv (a + r + T * k))) :=
  (phase_block_uniform_weight_term_summable
    hδ0 hδ1 hstep htv a T hT hd hc hcC).hasSum.tendsto_sum_nat

/-- Remainder form: tsum minus finite head equals tail tsum. -/
theorem phase_block_uniform_weight_tsum_sub_finite_eq_tail
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
        - (∑ k ∈ Finset.range K,
            ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
      = ∑' k, ∑ r ∈ Finset.range T,
          c r * tv (a + r + T * (k + K)) := by
  have hsplit := phase_block_uniform_weight_tsum_eq_finite_add_tail
    hδ0 hδ1 hstep htv a T K hT hd hc hcC
  linarith

/-- Remainder tends to zero as the finite head grows. -/
theorem phase_block_uniform_weight_tsum_sub_finite_tendsto_zero
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    Tendsto (fun K : ℕ =>
      (∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
        - (∑ k ∈ Finset.range K,
            ∑ r ∈ Finset.range T, c r * tv (a + r + T * k)))
      atTop (𝓝 0) := by
  have h := phase_block_uniform_weight_finite_tendsto_tsum
    hδ0 hδ1 hstep htv a T hT hd hc hcC
  have hcst : Tendsto (fun _ : ℕ =>
      ∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
      atTop (𝓝 (∑' k, ∑ r ∈ Finset.range T,
        c r * tv (a + r + T * k))) := tendsto_const_nhds
  have h2 := hcst.sub h
  simpa using h2

/-- Middle window plus tail equals the tail tsum from its start. -/
theorem phase_block_uniform_weight_middle_add_tail_eq_tail_tsum
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K L : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑ k ∈ Finset.range L,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)))
      + (∑' k, ∑ r ∈ Finset.range T,
          c r * tv (a + r + T * (k + (K + L))))
    = ∑' k, ∑ r ∈ Finset.range T,
        c r * tv (a + r + T * (k + K)) := by
  have hthree :=
    phase_block_uniform_weight_tsum_eq_finite_add_middle_add_tail
      hδ0 hδ1 hstep htv a T K L hT hd hc hcC
  have hsplit := phase_block_uniform_weight_tsum_eq_finite_add_tail
    hδ0 hδ1 hstep htv a T K hT hd hc hcC
  linarith

/-- Finite head plus tail is bounded by the explicit geometric constant. -/
theorem phase_block_uniform_weight_finite_add_tail_le
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑ k ∈ Finset.range K,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
      + (∑' k, ∑ r ∈ Finset.range T,
          c r * tv (a + r + T * (k + K)))
    ≤ (C * ∑ r ∈ Finset.range T, tv (a + r))
        / (1 - (1 - δ) ^ T) := by
  have hsplit := phase_block_uniform_weight_tsum_eq_finite_add_tail
    hδ0 hδ1 hstep htv a T K hT hd hc hcC
  have hle := phase_block_uniform_weight_tsum_le
    hδ0 hδ1 hstep htv a T hT hd hc hcC
  linarith

/-- Finite head plus middle window does not exceed the full tsum. -/
theorem phase_block_uniform_weight_finite_add_middle_le_tsum
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K L : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑ k ∈ Finset.range K,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * k))
      + (∑ k ∈ Finset.range L,
          ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)))
    ≤ ∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * k) := by
  have hthree :=
    phase_block_uniform_weight_tsum_eq_finite_add_middle_add_tail
      hδ0 hδ1 hstep htv a T K L hT hd hc hcC
  have htail := @phase_block_uniform_weight_tail_tsum_nonneg tv d c
    htv a T (K + L) hc
  linarith

/-- Middle window alone does not exceed the full tsum. -/
theorem phase_block_uniform_weight_middle_le_tsum
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T K L : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    (∑ k ∈ Finset.range L,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * (k + K)))
    ≤ ∑' k, ∑ r ∈ Finset.range T, c r * tv (a + r + T * k) := by
  have h := phase_block_uniform_weight_finite_add_middle_le_tsum
    hδ0 hδ1 hstep htv a T K L hT hd hc hcC
  have hfin : 0 ≤ ∑ k ∈ Finset.range K,
      ∑ r ∈ Finset.range T, c r * tv (a + r + T * k) :=
    Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun r _ => mul_nonneg (hc r) (htv _)
  linarith

/-- Finite head Cesaro average tends to zero. -/
theorem phase_block_uniform_weight_finite_cesaro_tendsto_zero
    {tv d c : ℕ → ℝ} {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a T : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (hc : ∀ r, 0 ≤ c r)
    (hcC : ∀ r, c r ≤ C) :
    Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K,
        ∑ r ∈ Finset.range T, c r * tv (a + r + T * k)) / K)
      atTop (𝓝 0) := by
  have hfin := phase_block_uniform_weight_finite_tendsto_tsum
    hδ0 hδ1 hstep htv a T hT hd hc hcC
  have hdiv : Tendsto (fun K : ℕ => (K : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := hfin.mul hdiv
  simp only [mul_zero] at h
  exact h.congr fun K => by rw [div_eq_mul_inv]

end MergingPhaseBlockUniformTsumFive
