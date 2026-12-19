import Mathlib

/-! Merging-coefficient limit companion (lean-d, consumer:
thinking-f residual phase-averaging / persistence). If the
varying coefficients d t are all at least delta in (0,1],
the offset sequence tends to zero, is summable, and its
total sum is at most tv 0 / delta. Abstract only:
concrete-kernel contraction, persistence, uniform gamma
and StepOnS are NOT established. -/

namespace MergingLimit

open Finset Filter Topology

/-- Geometric decay from time zero. -/
theorem tv_le_pow {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t)
    (hd : ∀ t, δ ≤ d t) :
    ∀ n : ℕ, tv n ≤ (1 - δ) ^ n * tv 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : tv (n + 1) ≤ (1 - δ) * tv n := by
      have h2 : (1 - d n) * tv n ≤ (1 - δ) * tv n :=
        mul_le_mul_of_nonneg_right (by linarith [hd n]) (htv n)
      linarith [hstep n]
    have h3 : (1 - δ) * tv n
        ≤ (1 - δ) * ((1 - δ) ^ n * tv 0) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have h4 : (1 - δ) * ((1 - δ) ^ n * tv 0)
        = (1 - δ) ^ (n + 1) * tv 0 := by
      rw [pow_succ]; ring
    linarith

/-- The offset sequence tends to zero. -/
theorem tendsto_zero {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t)
    (hd : ∀ t, δ ≤ d t) :
    Tendsto tv atTop (𝓝 0) := by
  have hr0 : (0 : ℝ) ≤ 1 - δ := by linarith
  have hr1 : 1 - δ < 1 := by linarith
  have hgeo : Tendsto (fun n : ℕ => (1 - δ) ^ n * tv 0)
      atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have h2 := h.mul_const (tv 0)
    simpa using h2
  exact squeeze_zero (fun n => htv n)
    (fun n => tv_le_pow hδ1 hstep htv hd n) hgeo

/-- The offset sequence is summable. -/
theorem summable_of_delta {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t)
    (hd : ∀ t, δ ≤ d t) :
    Summable tv := by
  have hr0 : (0 : ℝ) ≤ 1 - δ := by linarith
  have hr1 : 1 - δ < 1 := by linarith
  have hgeo : Summable (fun n : ℕ => (1 - δ) ^ n * tv 0) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_right (tv 0)
  exact Summable.of_nonneg_of_le htv
    (fun n => tv_le_pow hδ1 hstep htv hd n) hgeo

/-- Telescoping bound on every partial sum. -/
theorem delta_mul_sum_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t)
    (hd : ∀ t, δ ≤ d t) :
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

/-- Total sum at most tv 0 / delta. -/
theorem tsum_le_div {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t)
    (hd : ∀ t, δ ≤ d t) :
    ∑' t, tv t ≤ tv 0 / δ := by
  have hpart : ∀ N : ℕ, (∑ t ∈ Finset.range N, tv t)
      ≤ tv 0 / δ := by
    intro N
    rw [le_div_iff₀ hδ0]
    have h := delta_mul_sum_le hstep htv hd N
    have hN2 := htv N
    linarith [mul_comm δ (∑ t ∈ Finset.range N, tv t)]
  have hsum := (summable_of_delta hδ0 hδ1 hstep htv hd).hasSum
  exact le_of_tendsto_of_tendsto hsum.tendsto_sum_nat
    tendsto_const_nhds (Eventually.of_forall hpart)

end MergingLimit
