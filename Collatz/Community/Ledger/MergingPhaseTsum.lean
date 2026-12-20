import Mathlib

/-! Phase tsum companion (lean-d, consumer: thinking-f residual
phase-averaging / persistence). Companion to MergingPhaseLimit:
phase tsum bound, uniform-over-phase tsum bound, phase tail tsum
bound. Abstract only: concrete-kernel contraction, persistence,
uniform gamma and StepOnS are NOT established. -/

namespace MergingPhaseTsum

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

/-- Phase tsum bound with explicit geometric constant. -/
theorem phase_tsum_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    (∑' k, tv (a + r + T * k))
      ≤ tv (a + r) / (1 - (1 - δ) ^ T) := by
  set q : ℝ := (1 - δ) ^ T with hqdef
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) T
  have hq1 : q < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hsum : ∀ M : ℕ, (∑ k ∈ Finset.range M, tv (a + r + T * k))
      ≤ tv (a + r) / (1 - q) := by
    intro M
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
  have htend : Tendsto
      (fun M => ∑ k ∈ Finset.range M, tv (a + r + T * k))
      atTop (𝓝 (∑' k, tv (a + r + T * k))) :=
    (phase_summable hδ0 hδ1 hstep htv a r T hT hd).hasSum.tendsto_sum_nat
  exact le_of_tendsto' htend hsum

/-- Uniform-over-phase tsum bound (phase offset absorbed). -/
theorem phase_tsum_le_uniform {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    (∑' k, tv (a + r + T * k))
      ≤ tv a / (1 - (1 - δ) ^ T) := by
  have h1 := phase_tsum_le hδ0 hδ1 hstep htv a r T hT hd
  have h2 : tv (a + r) ≤ tv a := by
    have h := tv_add_le_pow hδ1 hstep htv a hd r
    have hpow : (1 - δ) ^ r ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    nlinarith [h, hpow, htv a, pow_nonneg (show (0:ℝ) ≤ 1 - δ by linarith) r]
  have hden : (0 : ℝ) < 1 - (1 - δ) ^ T := by
    have hq1 : (1 - δ) ^ T < 1 :=
      pow_lt_one₀ (by linarith) (by linarith) (by omega)
    linarith
  have h3 : tv (a + r) / (1 - (1 - δ) ^ T)
      ≤ tv a / (1 - (1 - δ) ^ T) :=
    by
      have hmul := mul_le_mul_of_nonneg_right h2
        (inv_nonneg.mpr (le_of_lt hden))
      simpa [div_eq_mul_inv] using hmul
  linarith

/-- Phase tail tsum bound after K full periods. -/
theorem phase_tail_tsum_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T K : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    (∑' k, tv (a + r + T * (k + K)))
      ≤ ((1 - δ) ^ T) ^ K * tv (a + r) / (1 - (1 - δ) ^ T) := by
  have h1 := phase_tsum_le hδ0 hδ1 hstep htv (a + T * K) r T hT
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
  have h3 : tv (a + T * K + r) / (1 - (1 - δ) ^ T)
      ≤ ((1 - δ) ^ T) ^ K * tv (a + r) / (1 - (1 - δ) ^ T) :=
    by
      have hmul := mul_le_mul_of_nonneg_right h2
        (inv_nonneg.mpr (le_of_lt hden))
      simpa [div_eq_mul_inv] using hmul
  linarith

end MergingPhaseTsum
