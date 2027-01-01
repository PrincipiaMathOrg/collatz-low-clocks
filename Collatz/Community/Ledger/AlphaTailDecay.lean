import Mathlib

/-!
Alpha-tail weighted decay core (part lean-77ece3a5d1b2).

Abstract interface for the alpha-tail inequality (I) supermartingale decay:
if a nonnegative weight `F` satisfies the one-step decay
`F (τ+1) ≤ exp (-0.16) * F τ` for every `τ`, then `F` decays like
`exp (-0.16 * τ)`, delayed values contract by `exp (-0.16 * d)`, and the
tail of `F` is summable with an explicit geometric bound.

The one-step decay inequality (I) itself, and the identification of any
concrete Row314 weight with such an `F`, are explicit hypotheses here;
they are NOT proved in this file. This is a conditional interface only.
-/

namespace CollatzConjecture.AlphaTailDecay

/-- Per-step decay rate `exp (-0.16)`. -/
noncomputable def rate : ℝ := Real.exp (-(16 : ℝ) / 100)

theorem rate_pos : 0 < rate := Real.exp_pos _

theorem rate_lt_one : rate < 1 := by
  unfold rate
  rw [Real.exp_lt_one_iff]
  norm_num

/-- Iterated decay: one-step decay at every step gives exponential decay. -/
theorem decay_iterate (F : ℕ → ℝ) (_hF : ∀ τ, 0 ≤ F τ)
    (hstep : ∀ τ, F (τ + 1) ≤ rate * F τ) :
    ∀ τ, F τ ≤ rate ^ τ * F 0 := by
  intro τ
  induction τ with
  | zero => simp
  | succ k ih =>
      calc F (k + 1) ≤ rate * F k := hstep k
        _ ≤ rate * (rate ^ k * F 0) :=
            mul_le_mul_of_nonneg_left ih rate_pos.le
        _ = rate ^ (k + 1) * F 0 := by ring

/-- The decay bound in exponential form: `F τ ≤ exp (-0.16 * τ) * F 0`. -/
theorem decay_exp_form (F : ℕ → ℝ) (hF : ∀ τ, 0 ≤ F τ)
    (hstep : ∀ τ, F (τ + 1) ≤ rate * F τ) (τ : ℕ) :
    F τ ≤ Real.exp (-(16 : ℝ) / 100 * τ) * F 0 := by
  have h := decay_iterate F hF hstep τ
  have hpow : rate ^ τ = Real.exp (-(16 : ℝ) / 100 * τ) := by
    unfold rate
    rw [← Real.exp_nat_mul]
    ring_nf
  rwa [hpow] at h

/-- Delay lemma: starting the decay at time `τ`, after `d` further steps
the weight has contracted by `rate ^ d`. -/
theorem decay_delay (F : ℕ → ℝ) (hF : ∀ τ, 0 ≤ F τ)
    (hstep : ∀ τ, F (τ + 1) ≤ rate * F τ) (τ d : ℕ) :
    F (τ + d) ≤ rate ^ d * F τ := by
  have h := decay_iterate (fun k => F (τ + k)) (fun k => hF (τ + k))
    (fun k => hstep (τ + k)) d
  simpa using h

/-- The geometric tail of the rate is summable. -/
theorem summable_rate_pow : Summable fun k : ℕ => rate ^ k :=
  summable_geometric_of_lt_one rate_pos.le rate_lt_one

/-- Explicit alpha-tail bound: the tail from `τ` onward of the pure rate
is `rate ^ τ / (1 - rate)`. -/
theorem tail_rate_tsum (τ : ℕ) :
    ∑' k : ℕ, rate ^ (τ + k) = rate ^ τ / (1 - rate) := by
  have h1 : (∑' k : ℕ, rate ^ (τ + k)) = rate ^ τ * ∑' k : ℕ, rate ^ k := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [pow_add]
  rw [h1, tsum_geometric_of_lt_one rate_pos.le rate_lt_one]
  field_simp

/-- Weighted tail summability: any nonnegative `F` dominated by a constant
multiple of the decaying rate has a summable tail. This is the form needed
for C_merge-style summability, conditional on the domination hypothesis. -/
theorem summable_of_decay_bound (F : ℕ → ℝ) (C : ℝ)
    (hF : ∀ τ, 0 ≤ F τ) (hbound : ∀ τ, F τ ≤ C * rate ^ τ) :
    Summable F :=
  Summable.of_nonneg_of_le hF hbound
    (summable_rate_pow.mul_left C)

/-- Corollary: one-step decay (I) alone implies summability of `F`. -/
theorem summable_of_step_decay (F : ℕ → ℝ) (hF : ∀ τ, 0 ≤ F τ)
    (hstep : ∀ τ, F (τ + 1) ≤ rate * F τ) :
    Summable F :=
  summable_of_decay_bound F (F 0) hF (fun τ => by
    have h := decay_iterate F hF hstep τ
    rwa [mul_comm] at h)

end CollatzConjecture.AlphaTailDecay
