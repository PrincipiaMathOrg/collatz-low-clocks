import Mathlib

/-! Eventual merging-tail companion (lean-d, consumer:
thinking-f residual phase-averaging / persistence). If the
varying coefficients d t are at least delta in (0,1] only
eventually (t >= a), the shifted offset sequence tends to
zero, is summable, and its total sum is at most tv a / delta.
Abstract only: concrete-kernel contraction, persistence,
uniform gamma and StepOnS are NOT established. -/

namespace MergingTail

open Finset Filter Topology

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

/-- The shifted offset sequence tends to zero. -/
theorem tendsto_zero_shift {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    Tendsto (fun n => tv (a + n)) atTop (𝓝 0) := by
  have hr0 : (0 : ℝ) ≤ 1 - δ := by linarith
  have hr1 : 1 - δ < 1 := by linarith
  have hgeo : Tendsto (fun n : ℕ => (1 - δ) ^ n * tv a)
      atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have h2 := h.mul_const (tv a)
    simpa using h2
  exact squeeze_zero (fun n => htv (a + n))
    (fun n => tv_add_le_pow hδ1 hstep htv a hd n) hgeo

/-- The shifted offset sequence is summable. -/
theorem summable_shift {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    Summable (fun n => tv (a + n)) := by
  have hr0 : (0 : ℝ) ≤ 1 - δ := by linarith
  have hr1 : 1 - δ < 1 := by linarith
  have hgeo : Summable (fun n : ℕ => (1 - δ) ^ n * tv a) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_right (tv a)
  exact Summable.of_nonneg_of_le (fun n => htv (a + n))
    (fun n => tv_add_le_pow hδ1 hstep htv a hd n) hgeo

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

/-- Shifted total sum at most tv a / delta. -/
theorem tsum_shift_le_div {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    ∑' n, tv (a + n) ≤ tv a / δ := by
  have hpart : ∀ N : ℕ, (∑ t ∈ Finset.range N, tv (a + t))
      ≤ tv a / δ := by
    intro N
    rw [le_div_iff₀ hδ0]
    have h := delta_mul_sum_le hstep htv a hd N
    have hN2 := htv (a + N)
    linarith [mul_comm δ (∑ t ∈ Finset.range N, tv (a + t))]
  have hsum := (summable_shift hδ0 hδ1 hstep htv a hd).hasSum
  exact le_of_tendsto_of_tendsto hsum.tendsto_sum_nat
    tendsto_const_nhds (Eventually.of_forall hpart)

end MergingTail
