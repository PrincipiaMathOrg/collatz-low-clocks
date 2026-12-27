import Mathlib

/-! Phase-subsequence limit companion (lean-d, consumer:
thinking-f residual phase-averaging / persistence). Companion to
MergingOffsetPhase: each phase subsequence tends to zero, is
summable, and its Cesaro average is O(1/M). Abstract only:
concrete-kernel contraction, persistence, uniform gamma and
StepOnS are NOT established. -/

namespace MergingPhaseLimit

open Filter Topology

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

/-- Phase subsequence dominated by a geometric sequence. -/
theorem phase_le_geom {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T k : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    tv (a + r + T * k)
      ≤ ((1 - δ) ^ T) ^ k * tv (a + r) := by
  have h := tv_add_le_pow hδ1 hstep htv (a + r)
    (fun t ht => hd t (by omega)) (T * k)
  have heq1 : a + r + T * k = a + r + T * k := rfl
  have heq2 : (1 - δ) ^ (T * k) = ((1 - δ) ^ T) ^ k := by
    rw [← pow_mul]
  rw [heq2] at h
  exact h

/-- Each phase subsequence tends to zero. -/
theorem phase_tendsto_zero {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    Tendsto (fun k => tv (a + r + T * k)) atTop (𝓝 0) := by
  have hq0 : (0 : ℝ) ≤ (1 - δ) ^ T := pow_nonneg (by linarith) T
  have hq1 : (1 - δ) ^ T < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hgeom : Tendsto (fun k => ((1 - δ) ^ T) ^ k * tv (a + r))
      atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have h2 := h.mul_const (tv (a + r))
    simpa using h2
  exact squeeze_zero
    (fun k => htv (a + r + T * k))
    (fun k => phase_le_geom hδ1 hstep htv a r T k hd)
    hgeom

/-- Each phase subsequence is summable. -/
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

/-- Phase Cesaro average is O(1/M) with explicit constant. -/
theorem phase_average_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (M : ℕ) (hM : 0 < M) :
    (∑ k ∈ Finset.range M, tv (a + r + T * k)) / M
      ≤ tv (a + r) / ((M : ℝ) * (1 - (1 - δ) ^ T)) := by
  set q : ℝ := (1 - δ) ^ T with hqdef
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) T
  have hq1 : q < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hsum : (∑ k ∈ Finset.range M, tv (a + r + T * k))
      ≤ tv (a + r) / (1 - q) := by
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
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hden : (0 : ℝ) < 1 - q := by linarith
  rw [div_le_div_iff₀ hM' (by positivity : (0:ℝ) < (M:ℝ) * (1 - q))]
  have h2 : (∑ k ∈ Finset.range M, tv (a + r + T * k)) * (1 - q)
      ≤ tv (a + r) := by
    rw [le_div_iff₀ hden] at hsum
    linarith [hsum]
  nlinarith [h2, hM', htv (a + r)]

end MergingPhaseLimit
