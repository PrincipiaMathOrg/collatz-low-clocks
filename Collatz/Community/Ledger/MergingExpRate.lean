import Mathlib

/-! Exponential-rate merging-tail companion (lean-d, consumer:
thinking-f residual phase-averaging / persistence). An eventual
coefficient floor delta gives tv (a+N) at most exp (-delta*N)
times tv a, and the same exponential bound for window sums.
Abstract only: concrete-kernel contraction, persistence,
uniform gamma and StepOnS are NOT established. -/

namespace MergingExpRate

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

/-- One minus delta is at most exp (-delta). -/
theorem one_sub_le_exp_neg (δ : ℝ) : 1 - δ ≤ Real.exp (-δ) := by
  have h := Real.add_one_le_exp (-δ)
  linarith

/-- Exponential decay after the eventual threshold. -/
theorem tv_add_le_exp {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (N : ℕ) :
    tv (a + N) ≤ Real.exp (-δ * N) * tv a := by
  have hgeo := tv_add_le_pow hδ1 hstep htv a hd N
  have hpow : (1 - δ) ^ N ≤ Real.exp (-δ) ^ N :=
    pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg δ) N
  have hexp : Real.exp (-δ) ^ N = Real.exp (-δ * N) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hmul : (1 - δ) ^ N * tv a
      ≤ Real.exp (-δ * N) * tv a := by
    rw [← hexp]
    exact mul_le_mul_of_nonneg_right hpow (htv a)
  linarith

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

/-- Window sum bound with exponential decay in window start. -/
theorem window_sum_le_exp {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (N M : ℕ) :
    (∑ t ∈ Finset.range M, tv (a + N + t))
      ≤ Real.exp (-δ * N) * tv a / δ := by
  have h := delta_mul_sum_le hstep htv (a + N)
    (fun t ht => hd t (by omega)) M
  have hsum : (∑ t ∈ Finset.range M, tv (a + N + t))
      ≤ tv (a + N) / δ := by
    rw [le_div_iff₀ hδ0]
    have hN2 := htv (a + N + M)
    linarith [mul_comm δ (∑ t ∈ Finset.range M, tv (a + N + t))]
  have hdecay := tv_add_le_exp hδ0 hδ1 hstep htv a hd N
  have hdiv : tv (a + N) / δ
      ≤ Real.exp (-δ * N) * tv a / δ := by
    have h := mul_le_mul_of_nonneg_right hdecay
      (le_of_lt (inv_pos.mpr hδ0))
    simpa [div_eq_mul_inv] using h
  exact le_trans hsum hdiv

end MergingExpRate
