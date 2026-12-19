import Mathlib

/-! Offset-phase merging assembly (lean-d, consumer: thinking-f
residual phase-averaging / persistence). An eventual coefficient
floor delta gives, for every phase offset r and period T, geometric
decay along the phase subsequence tv (a+r+T*k), an exponential bound
uniform over phases, and a phase-sum bound with denominator
1-(1-delta)^T. Abstract only: concrete-kernel contraction,
persistence, uniform gamma and StepOnS are NOT established. -/

namespace MergingOffsetPhase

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

/-- One period step along a fixed phase. -/
theorem phase_step_pow {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T k : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    tv (a + r + T * (k + 1))
      ≤ (1 - δ) ^ T * tv (a + r + T * k) := by
  have h := tv_add_le_pow hδ1 hstep htv (a + r + T * k)
    (fun t ht => hd t (by omega)) T
  have heq : a + r + T * k + T = a + r + T * (k + 1) := by ring
  rw [heq] at h
  exact h

/-- Geometric decay along a fixed phase subsequence. -/
theorem phase_decay_pow {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    ∀ k : ℕ, tv (a + r + T * k)
      ≤ ((1 - δ) ^ T) ^ k * tv (a + r) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstepk := phase_step_pow hδ1 hstep htv a r T k hd
    have hq : 0 ≤ (1 - δ) ^ T := pow_nonneg (by linarith) T
    have hmul : (1 - δ) ^ T * tv (a + r + T * k)
        ≤ (1 - δ) ^ T * (((1 - δ) ^ T) ^ k * tv (a + r)) :=
      mul_le_mul_of_nonneg_left ih hq
    have heq : (1 - δ) ^ T * (((1 - δ) ^ T) ^ k * tv (a + r))
        = ((1 - δ) ^ T) ^ (k + 1) * tv (a + r) := by
      rw [pow_succ]; ring
    linarith

/-- Exponential phase bound, uniform over the phase offset. -/
theorem phase_decay_exp_uniform {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T k : ℕ)
    (hd : ∀ t, a ≤ t → δ ≤ d t) :
    tv (a + r + T * k)
      ≤ Real.exp (-δ * (T * k : ℕ)) * tv a := by
  have hgeo := tv_add_le_pow hδ1 hstep htv a hd (r + T * k)
  have heq : a + (r + T * k) = a + r + T * k := by ring
  rw [heq] at hgeo
  have hbase : 1 - δ ≤ Real.exp (-δ) := by
    have h := Real.add_one_le_exp (-δ)
    linarith
  have hpow : (1 - δ) ^ (r + T * k)
      ≤ Real.exp (-δ * (T * k : ℕ)) := by
    have h1 : (1 - δ) ^ (r + T * k)
        ≤ Real.exp (-δ) ^ (r + T * k) :=
      pow_le_pow_left₀ (by linarith) hbase _
    have h2 : Real.exp (-δ) ^ (r + T * k)
        = Real.exp (-δ * ((r + T * k : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h3 : Real.exp (-δ * ((r + T * k : ℕ) : ℝ))
        ≤ Real.exp (-δ * (T * k : ℕ)) := by
      apply Real.exp_le_exp.mpr
      have hr : (0 : ℝ) ≤ r := by positivity
      have hcast : ((r + T * k : ℕ) : ℝ)
          = (r : ℝ) + ((T * k : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      nlinarith [hδ0, hr]
    linarith
  have hmul : (1 - δ) ^ (r + T * k) * tv a
      ≤ Real.exp (-δ * (T * k : ℕ)) * tv a :=
    mul_le_mul_of_nonneg_right hpow (htv a)
  linarith

/-- Phase-sum bound with the period geometric denominator. -/
theorem phase_sum_le {tv d : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - d t) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (a r T : ℕ) (hT : 0 < T)
    (hd : ∀ t, a ≤ t → δ ≤ d t) (M : ℕ) :
    (∑ k ∈ Finset.range M, tv (a + r + T * k))
      ≤ tv (a + r) / (1 - (1 - δ) ^ T) := by
  set q : ℝ := (1 - δ) ^ T with hqdef
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) T
  have hq1 : q < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hterm : ∀ k ∈ Finset.range M,
      tv (a + r + T * k) ≤ q ^ k * tv (a + r) := by
    intro k _
    have h := phase_decay_pow hδ1 hstep htv a r T hd k
    have heq : a + r + T * k = a + r + T * k := rfl
    simpa [hqdef] using h
  have hsum : (∑ k ∈ Finset.range M, tv (a + r + T * k))
      ≤ (∑ k ∈ Finset.range M, q ^ k) * tv (a + r) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hterm
  have hgeom := geom_sum_mul q M
  have hqM : 0 ≤ q ^ M := pow_nonneg hq0 M
  have hden : (0 : ℝ) < 1 - q := by linarith
  rw [le_div_iff₀ hden]
  have htv' : 0 ≤ tv (a + r) := htv (a + r)
  have hprod := mul_le_mul_of_nonneg_right hsum (le_of_lt hden)
  have heq : ((∑ k ∈ Finset.range M, q ^ k) * tv (a + r)) * (1 - q)
      = tv (a + r) * (1 - q ^ M) := by
    linear_combination -tv (a + r) * hgeom
  have hle : tv (a + r) * (1 - q ^ M) ≤ tv (a + r) := by
    nlinarith [mul_nonneg htv' hqM]
  linarith [hprod, heq, hle]

end MergingOffsetPhase
