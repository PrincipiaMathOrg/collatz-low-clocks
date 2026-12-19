import Mathlib

/-!
Competing-risk bounds + interpolation counterexample (lean-b,
lean-42b6da9014fd, thinking-f).  Abstract algebra only; persistence
NOT established, no census instantiation.

STATEMENT HYGIENE: the delegate's part (1) as literally stated
(only `0 <= h0 t <= c0`, `0 <= h1 t <= c1`, `S 0 = 1`,
`S (t+1) = S t * (1 - (h0 t + h1 t))`) is FALSE without a sign
hypothesis: take `h0 0 = 0, h1 0 = 10` so `S 1 = -9`, and
`h0 1 = 1, h1 1 = 0, c0 = 1, c1 = 10`; then at `t = 1` the left
summand is `-9 * max 0 (1 - 10) = 0` while the middle summand is
`-9 * 1 = -9`, so `0 <= -9` would be required.  The hazard
reading needs `h0 t + h1 t <= 1` (hence `S t >= 0`).  Below we
prove the bound under the explicit hypothesis `0 <= S t`, and
derive that hypothesis from `h0 t + h1 t <= 1`.  This is a
correction of a false literal form, not a weakening of the
intended claim.
-/

namespace CompetingRisk

open Finset

/-- Pointwise competing-risk sandwich: `max 0 (h - c1) <= h0`
and `h0 <= min h c0` when `h = h0 + h1`, `0 <= h0 <= c0`,
`0 <= h1 <= c1`. -/
theorem pointwise_sandwich {h0 h1 c0 c1 : ℝ}
    (hh0 : 0 ≤ h0) (hh0c : h0 ≤ c0) (hh1 : 0 ≤ h1) (hh1c : h1 ≤ c1) :
    max 0 (h0 + h1 - c1) ≤ h0 ∧ h0 ≤ min (h0 + h1) c0 := by
  constructor
  · apply max_le hh0
    linarith
  · exact le_min (by linarith) hh0c

/-- Summed competing-risk bounds under the explicit sign
hypothesis `0 <= S t` (see hygiene note above). -/
theorem sum_sandwich {T : ℕ} {S h0 h1 : ℕ → ℝ} {c0 c1 : ℝ}
    (hS : ∀ t ∈ range T, 0 ≤ S t)
    (hh0 : ∀ t ∈ range T, 0 ≤ h0 t ∧ h0 t ≤ c0)
    (hh1 : ∀ t ∈ range T, 0 ≤ h1 t ∧ h1 t ≤ c1) :
    (∑ t ∈ range T, S t * max 0 (h0 t + h1 t - c1)) ≤
        ∑ t ∈ range T, S t * h0 t ∧
      (∑ t ∈ range T, S t * h0 t) ≤
        ∑ t ∈ range T, S t * min (h0 t + h1 t) c0 := by
  constructor
  · apply Finset.sum_le_sum
    intro t ht
    exact mul_le_mul_of_nonneg_left
      (pointwise_sandwich (hh0 t ht).1 (hh0 t ht).2
        (hh1 t ht).1 (hh1 t ht).2).1 (hS t ht)
  · apply Finset.sum_le_sum
    intro t ht
    exact mul_le_mul_of_nonneg_left
      (pointwise_sandwich (hh0 t ht).1 (hh0 t ht).2
        (hh1 t ht).1 (hh1 t ht).2).2 (hS t ht)

/-- Survival weights stay nonnegative when hazards are at most 1:
`S 0 = 1`, `S (t+1) = S t * (1 - (h0 t + h1 t))`,
`0 <= h0 t + h1 t <= 1` gives `0 <= S t` for all `t`. -/
theorem survival_nonneg {S h0 h1 : ℕ → ℝ}
    (hS0 : S 0 = 1)
    (hstep : ∀ t, S (t + 1) = S t * (1 - (h0 t + h1 t)))
    (hh : ∀ t, h0 t + h1 t ≤ 1) :
    ∀ t, 0 ≤ S t := by
  intro t
  induction t with
  | zero => rw [hS0]; norm_num
  | succ t ih =>
      rw [hstep t]
      exact mul_nonneg ih (by linarith [hh t])

/-- Full intended form: hazards in `[0, c0]`, `[0, c1]` with
total hazard at most 1 at each step. -/
theorem competing_risk_bounds {T : ℕ} {S h0 h1 : ℕ → ℝ} {c0 c1 : ℝ}
    (hS0 : S 0 = 1)
    (hstep : ∀ t, S (t + 1) = S t * (1 - (h0 t + h1 t)))
    (hh0 : ∀ t, 0 ≤ h0 t ∧ h0 t ≤ c0)
    (hh1 : ∀ t, 0 ≤ h1 t ∧ h1 t ≤ c1)
    (hh : ∀ t, h0 t + h1 t ≤ 1) :
    (∑ t ∈ range T, S t * max 0 (h0 t + h1 t - c1)) ≤
        ∑ t ∈ range T, S t * h0 t ∧
      (∑ t ∈ range T, S t * h0 t) ≤
        ∑ t ∈ range T, S t * min (h0 t + h1 t) c0 :=
  sum_sandwich
    (fun t _ => survival_nonneg hS0 hstep hh t)
    (fun t _ => hh0 t) (fun t _ => hh1 t)

/-- Two-function interpolation counterexample:
`Gamma mu = min (2^mu) (2^(-mu))` has `Gamma 0 = 1 >
sqrt (Gamma (-1) * Gamma 1) = 1/2`, so endpoint certificates
do not interpolate to the midpoint for inf-of-affine-log
families. -/
theorem gamma_counterexample :
    Real.sqrt (min ((2 : ℝ) ^ (-1 : ℝ)) ((2 : ℝ) ^ (-(-1 : ℝ))) *
        min ((2 : ℝ) ^ (1 : ℝ)) ((2 : ℝ) ^ (-(1 : ℝ)))) <
      min ((2 : ℝ) ^ (0 : ℝ)) ((2 : ℝ) ^ (-(0 : ℝ))) := by
  have h1 : min ((2 : ℝ) ^ (-1 : ℝ)) ((2 : ℝ) ^ (-(-1 : ℝ))) = 1 / 2 := by
    rw [show (-(-1 : ℝ)) = 1 by norm_num]
    rw [Real.rpow_neg_one, Real.rpow_one]
    norm_num
  have h2 : min ((2 : ℝ) ^ (1 : ℝ)) ((2 : ℝ) ^ (-(1 : ℝ))) = 1 / 2 := by
    rw [Real.rpow_neg_one, Real.rpow_one]
    norm_num
  have h0 : min ((2 : ℝ) ^ (0 : ℝ)) ((2 : ℝ) ^ (-(0 : ℝ))) = 1 := by
    simp
  rw [h1, h2, h0]
  rw [show (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 by norm_num]
  rw [Real.sqrt_sq (by norm_num)]
  norm_num

/-- Sup-of-affine convexity, finite nonempty family:
`f mu = sup_i (a i * mu + b i)` satisfies
`f (theta * x + (1 - theta) * y) <= theta * f x + (1 - theta) * f y`
for `0 <= theta <= 1`.  Hence log-Gamma as a sup of affine
functions is convex (log-convex Gamma); the inf form above is
not. -/
theorem sup_affine_convex {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (hs : s.Nonempty) {a b : ι → ℝ}
    {θ x y : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    s.sup' hs (fun i => a i * (θ * x + (1 - θ) * y) + b i) ≤
      θ * s.sup' hs (fun i => a i * x + b i) +
        (1 - θ) * s.sup' hs (fun i => a i * y + b i) := by
  apply Finset.sup'_le
  intro i hi
  have hxi : a i * x + b i ≤ s.sup' hs (fun i => a i * x + b i) :=
    Finset.le_sup' (fun i => a i * x + b i) hi
  have hyi : a i * y + b i ≤ s.sup' hs (fun i => a i * y + b i) :=
    Finset.le_sup' (fun i => a i * y + b i) hi
  have e : a i * (θ * x + (1 - θ) * y) + b i =
      θ * (a i * x + b i) + (1 - θ) * (a i * y + b i) := by ring
  rw [e]
  exact add_le_add
    (mul_le_mul_of_nonneg_left hxi hθ0)
    (mul_le_mul_of_nonneg_left hyi (by linarith))

end CompetingRisk
