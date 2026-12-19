import Mathlib

/-! Weighted first-moment merging-tail companion (lean-d,
consumer: thinking-f residual phase-averaging / persistence).
An eventual coefficient floor delta bounds the weighted sum
sum (t+1) * tv (a+t) by tv a / delta^2 and gives the
quantitative rate N * tv (a+N) at most tv a / delta.
Abstract only: concrete-kernel contraction, persistence,
uniform gamma and StepOnS are NOT established. -/

namespace MergingWeighted

open Finset Filter Topology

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

/-- Weighted telescoping with boundary term: delta times the
weighted partial sum, plus N * tv (a+N), is at most the
unweighted partial sum. -/
theorem delta_mul_weighted_sum_add_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    ∀ N : ℕ,
      δ * (∑ t ∈ Finset.range N, (t + 1 : ℝ) * tv (a + t))
        + N * tv (a + N)
        ≤ ∑ t ∈ Finset.range N, tv (a + t) := by
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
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
    have hw : δ * ((n + 1 : ℝ) * tv (a + n))
        ≤ (n + 1 : ℝ) * (tv (a + n) - tv (a + (n + 1))) := by
      have hn : (0 : ℝ) ≤ n + 1 := by positivity
      have h := mul_le_mul_of_nonneg_left hδtv hn
      have e1 : (n + 1 : ℝ) * (δ * tv (a + n))
          = δ * ((n + 1 : ℝ) * tv (a + n)) := by ring
      rwa [e1] at h
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
      push_cast; ring
    have hdist : δ * ((∑ t ∈ Finset.range n,
          (t + 1 : ℝ) * tv (a + t)) + ((n : ℝ) + 1) * tv (a + n))
        = δ * (∑ t ∈ Finset.range n, (t + 1 : ℝ) * tv (a + t))
          + δ * (((n : ℝ) + 1) * tv (a + n)) := by ring
    rw [hcast, hdist]
    have hw' : δ * (((n : ℝ) + 1) * tv (a + n))
        ≤ ((n : ℝ) + 1) * (tv (a + n) - tv (a + (n + 1))) := hw
    linarith

/-- First-moment bound: delta^2 times the weighted partial
sum is at most tv a. -/
theorem delta_sq_mul_weighted_sum_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (N : ℕ) :
    δ ^ 2 * (∑ t ∈ Finset.range N, (t + 1 : ℝ) * tv (a + t))
      ≤ tv a := by
  have hw := delta_mul_weighted_sum_add_le hstep htv a hd N
  have hs := delta_mul_sum_le hstep htv a hd N
  have hNtv : (0 : ℝ) ≤ N * tv (a + N) := by
    apply mul_nonneg (by positivity) (htv (a + N))
  have hδW : δ * (∑ t ∈ Finset.range N, (t + 1 : ℝ) * tv (a + t))
      ≤ ∑ t ∈ Finset.range N, tv (a + t) := by linarith
  have h := mul_le_mul_of_nonneg_left hδW (le_of_lt hδ0)
  have e1 : δ * (δ * (∑ t ∈ Finset.range N,
        (t + 1 : ℝ) * tv (a + t)))
      = δ ^ 2 * (∑ t ∈ Finset.range N, (t + 1 : ℝ) * tv (a + t)) := by
    ring
  rw [e1] at h
  have htvN := htv (a + N)
  linarith

/-- Quantitative rate: N * tv (a+N) is at most tv a / delta,
so tv (a+N) is at most tv a / (delta * N) for N positive. -/
theorem mul_tv_add_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (N : ℕ) :
    N * tv (a + N) ≤ tv a / δ := by
  have hw := delta_mul_weighted_sum_add_le hstep htv a hd N
  have hs := delta_mul_sum_le hstep htv a hd N
  have hWnn : (0 : ℝ) ≤
      ∑ t ∈ Finset.range N, (t + 1 : ℝ) * tv (a + t) :=
    Finset.sum_nonneg (fun t _ =>
      mul_nonneg (by positivity) (htv (a + t)))
  have hδW : (0 : ℝ) ≤ δ *
      (∑ t ∈ Finset.range N, (t + 1 : ℝ) * tv (a + t)) :=
    mul_nonneg (le_of_lt hδ0) hWnn
  have hNle : N * tv (a + N)
      ≤ ∑ t ∈ Finset.range N, tv (a + t) := by linarith
  have h := mul_le_mul_of_nonneg_left hNle (le_of_lt hδ0)
  rw [le_div_iff₀ hδ0]
  have htvN := htv (a + N)
  have e1 : δ * (N * tv (a + N)) = N * tv (a + N) * δ := by ring
  rw [e1] at h
  linarith

end MergingWeighted
