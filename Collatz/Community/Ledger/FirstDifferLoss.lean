import Mathlib
import Collatz.Community.Ledger.PairTiltRatios

/-!
# First-differ block loss identities + equal-step survival DP bound
(delegate lean-75b82c01268c)

Source: compute note n-066f57b5e4 sec. 3 (first-differ block factor
`B*(21)/B*(16) <= 0.89464`), coordinator audit n-0bfe310115
(`differ_loss` must carry the `Q(surv)` factor, script form), and
PairTiltRatios.lean (landed lean-4059ca46ee82) for the exact
differ-node ratios. Census numbers are NOT formalized here.

Setting: real `p` with `1/2 < p < 1` for the loss identities (in the
application `p = log_3 2`); the DP bound needs only `0 < p < 1`.
`m > 0` is the pair-tilt potential in `U = K * m` units before the
differ step.

Proved in full:
(1) `differ_loss_neg`: at a differ node with `g <= -1`,
    `m * (1 - ratio) = 2*p - 1` exactly.
(2) `differ_loss_zero`: at `g = 0`,
    `m * (1 - ratio) = (2*p - 1) * (m + 1 - p)` exactly.
(3) `differ_loss_pos`: at `g >= 1`, ratio `= 1`, loss `= 0`.
    Raw algebraic forms `loss_neg_raw`, `loss_zero_raw` are the
    delegate's (1), (2) verbatim.

Equal-step survival DP, abstract recursive form: `survExpect p S h m`
is `E_Q[(m + ones - S*p) * 1_surv]` over common-bit patterns (bit 1
with probability `p`), where survival is min-height
`h + ones' - step*p > 0` at every step `<= S`; `survProb p S h` is
`Q(surv)`; `payoffExpect p alpha beta S h m` is
`E_Q[(alpha * m_S + beta) * 1_surv]`.

AUDIT FLAG / correction: the delegate's DP bound as stated
(`h > 0`, `m > 0` only) is FALSE. Counterexample
(`survExpect_counterexample`): `p = 3/5`, `S = 1`, `h = m = 1/10`
gives `survExpect = 3/10 > m` (the 0-bit dies, the 1-bit pays
`m + 1 - p`). The missing hypothesis is the invariant `p <= m - h`,
which holds in the application: `m = z_a + p`, `h = min (z_a) (z_h)`,
so `m - h >= p`, and `m`, `h` receive equal increments along equal
steps, preserving it. `survExpect_le` proves the corrected bound
`survExpect p S h m <= m` under `0 < h` and `p <= m - h` explicitly.
Equality holds when survival is certain (`S * p < h`,
`survExpect_eq_of_certain`, with `survProb = 1`); the full
"equality iff survival a.s." characterization is not formalized.

`payoffExpect_eq`: `payoffExpect p alpha beta S h m
  = alpha * survExpect p S h m + beta * survProb p S h`.
Hence the differ loss carries the `Q(surv)` factor (script form):
`differ_payoff_neg_le`: `E[1_surv * (m_S - (2*p-1))]
  <= m - (2*p-1) * Q(surv)` (g <= -1, constant loss), and
`differ_payoff_zero_le`: `E[1_surv * (m_S - (2*p-1)*(m_S+1-p))]
  <= (2-2*p) * m - (2*p-1)*(1-p) * Q(surv)` (g = 0, loss affine in
the random `m_S` at the differ step).

Not claimed: census/frontier numbers, `B*(21)/B*(16) <= 0.89464`,
post-differ decay, `L_I` tail bound, S cover / StepOnS, pointwise
`Q(B)`, callbacks, ChartAsk.
-/

namespace CollatzConjecture.FirstDifferLoss

open CollatzConjecture.PairTiltRatios

/-- Delegate (1), raw algebra: `m * (1 - (1 - (2*p-1)/m)) = 2*p - 1`. -/
theorem loss_neg_raw {p m : ℝ} (hm : m ≠ 0) :
    m * (1 - (1 - (2 * p - 1) / m)) = 2 * p - 1 := by
  have h : m * ((2 * p - 1) / m) = 2 * p - 1 := mul_div_cancel₀ _ hm
  linear_combination h

/-- Delegate (2), raw algebra:
`m * (1 - (1-p)*(2*m+1-2*p)/m) = (2*p-1) * (m + 1 - p)`. -/
theorem loss_zero_raw {p m : ℝ} (hm : m ≠ 0) :
    m * (1 - (1 - p) * (2 * m + 1 - 2 * p) / m)
      = (2 * p - 1) * (m + 1 - p) := by
  have h : m * ((1 - p) * (2 * m + 1 - 2 * p) / m)
      = (1 - p) * (2 * m + 1 - 2 * p) := mul_div_cancel₀ _ hm
  linear_combination -h

/-- (1) Differ loss at `g <= -1` is exactly `2*p - 1` in `m` units,
using `PairTiltRatios.ratio_neg`. -/
theorem differ_loss_neg {p m : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1)
    (g : ℤ) (hg : g ≤ -1) (hm : 0 < m) :
    m * (1 - tiltQ p / 2 * ((m + 1 - p) * Real.exp (-tiltLam p / 2)
      + (m - p) * Real.exp (tiltLam p / 2)) / m) = 2 * p - 1 := by
  rw [ratio_neg hp1 hp2 g hg (ne_of_gt hm)]
  exact loss_neg_raw (ne_of_gt hm)

/-- (2) Differ loss at `g = 0` is exactly `(2*p-1) * (m + 1 - p)`
in `m` units, using `PairTiltRatios.ratio_zero_eq`. -/
theorem differ_loss_zero {p m : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1)
    (hm : 0 < m) :
    m * (1 - tiltQ p / 2 * ((m + 1 - p) + (m - p))
      * Real.exp (-tiltLam p / 2) / m) = (2 * p - 1) * (m + 1 - p) := by
  rw [ratio_zero_eq hp1 hp2 hm]
  exact loss_zero_raw (ne_of_gt hm)

/-- (3) Differ loss at `g >= 1` is `0` (ratio exactly `1`),
using `PairTiltRatios.ratio_pos`. -/
theorem differ_loss_pos {p m : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1)
    (g : ℤ) (hg : 1 ≤ g) (hm : 0 < m) :
    m * (1 - tiltQ p / 2 * ((m + 1 - p) * Real.exp (tiltLam p / 2)
      + (m - p) * Real.exp (-tiltLam p / 2)) / m) = 0 := by
  rw [ratio_pos hp1 hp2 g hg (ne_of_gt hm)]
  simp

/-- `Q(surv)`: probability that min-height stays `> 0` through `S`
equal steps, common bit `1` with probability `p` (height increment
`1 - p`), bit `0` with probability `1 - p` (increment `-p`). -/
noncomputable def survProb (p : ℝ) : ℕ → ℝ → ℝ
  | 0, h => if 0 < h then 1 else 0
  | S + 1, h => if 0 < h then
      p * survProb p S (h + 1 - p) + (1 - p) * survProb p S (h - p)
    else 0

/-- `E_Q[(m + ones - S*p) * 1_surv]` over common-bit patterns:
`m` receives the same increments as the min-height `h`. -/
noncomputable def survExpect (p : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, h, m => if 0 < h then m else 0
  | S + 1, h, m => if 0 < h then
      p * survExpect p S (h + 1 - p) (m + 1 - p)
        + (1 - p) * survExpect p S (h - p) (m - p)
    else 0

/-- `E_Q[(alpha * m_S + beta) * 1_surv]`, affine terminal payoff. -/
noncomputable def payoffExpect (p alpha beta : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, h, m => if 0 < h then alpha * m + beta else 0
  | S + 1, h, m => if 0 < h then
      p * payoffExpect p alpha beta S (h + 1 - p) (m + 1 - p)
        + (1 - p) * payoffExpect p alpha beta S (h - p) (m - p)
    else 0

theorem survProb_of_nonpos {p : ℝ} (S : ℕ) {h : ℝ} (hh : h ≤ 0) :
    survProb p S h = 0 := by
  cases S <;> simp [survProb, not_lt.mpr hh]

theorem survExpect_of_nonpos {p : ℝ} (S : ℕ) {h m : ℝ} (hh : h ≤ 0) :
    survExpect p S h m = 0 := by
  cases S <;> simp [survExpect, not_lt.mpr hh]

theorem payoffExpect_of_nonpos {p alpha beta : ℝ} (S : ℕ)
    {h m : ℝ} (hh : h ≤ 0) :
    payoffExpect p alpha beta S h m = 0 := by
  cases S <;> simp [payoffExpect, not_lt.mpr hh]

/-- Corrected equal-step survival DP bound: under the invariant
`p <= m - h` (application: `m = z_a + p`, `h = min (z_a) (z_h)`),
`E_Q[(m + ones - S*p) * 1_surv] <= m`. Without `p <= m - h` this is
false; see `survExpect_counterexample`. -/
theorem survExpect_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (S : ℕ) {h m : ℝ}, 0 < h → p ≤ m - h → survExpect p S h m ≤ m := by
  intro S
  induction S with
  | zero =>
      intro h m hh _hd
      simp [survExpect, hh]
  | succ S ih =>
      intro h m hh hd
      have hstep : survExpect p (S + 1) h m
          = p * survExpect p S (h + 1 - p) (m + 1 - p)
            + (1 - p) * survExpect p S (h - p) (m - p) := by
        simp [survExpect, hh]
      rw [hstep]
      have ih1 : survExpect p S (h + 1 - p) (m + 1 - p) ≤ m + 1 - p :=
        ih (by linarith) (by linarith)
      by_cases h0 : 0 < h - p
      · have ih0 : survExpect p S (h - p) (m - p) ≤ m - p :=
          ih h0 (by linarith)
        calc p * survExpect p S (h + 1 - p) (m + 1 - p)
              + (1 - p) * survExpect p S (h - p) (m - p)
            ≤ p * (m + 1 - p) + (1 - p) * (m - p) :=
              add_le_add
                (mul_le_mul_of_nonneg_left ih1 hp0.le)
                (mul_le_mul_of_nonneg_left ih0 (by linarith))
          _ = m := by ring
      · rw [survExpect_of_nonpos S (le_of_not_gt h0)]
        have hpm : p ≤ m := by linarith
        have key : p * (m + 1 - p) ≤ m := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hpm)
            (show (0 : ℝ) ≤ 1 - p by linarith)]
        calc p * survExpect p S (h + 1 - p) (m + 1 - p) + (1 - p) * 0
            ≤ p * (m + 1 - p) := by
              have := mul_le_mul_of_nonneg_left ih1 hp0.le
              linarith
          _ ≤ m := key

/-- The delegate's DP bound without the invariant `p <= m - h` is
false: `p = 3/5`, `S = 1`, `h = m = 1/10` gives expectation `3/10`,
strictly above `m`. -/
theorem survExpect_counterexample :
    survExpect (3 / 5) 1 (1 / 10) (1 / 10) = 3 / 10
      ∧ (1 / 10 : ℝ) < 3 / 10 := by
  constructor
  · norm_num [survExpect]
  · norm_num

/-- Equality when survival is certain: if `S * p < h` then even the
all-zero pattern keeps min-height `> 0`, `Q(surv) = 1` and
`E_Q[(m + ones - S*p) * 1_surv] = m`. -/
theorem survProb_eq_one_of_certain {p : ℝ} (hp0 : 0 < p) :
    ∀ (S : ℕ) {h : ℝ}, (S : ℝ) * p < h → survProb p S h = 1 := by
  intro S
  induction S with
  | zero =>
      intro h hh
      simp [survProb, show (0 : ℝ) < h by simpa using hh]
  | succ S ih =>
      intro h hh
      have hh' : (0 : ℝ) < h := by
        have : (0 : ℝ) ≤ ((S : ℝ) + 1) * p :=
          mul_nonneg (by positivity) hp0.le
        push_cast at hh
        linarith
      have h1 : (S : ℝ) * p < h + 1 - p := by
        push_cast at hh; linarith
      have h0 : (S : ℝ) * p < h - p := by
        push_cast at hh; linarith
      simp [survProb, hh', ih h1, ih h0]

theorem survExpect_eq_of_certain {p : ℝ} (hp0 : 0 < p) :
    ∀ (S : ℕ) {h m : ℝ}, (S : ℝ) * p < h → survExpect p S h m = m := by
  intro S
  induction S with
  | zero =>
      intro h m hh
      simp [survExpect, show (0 : ℝ) < h by simpa using hh]
  | succ S ih =>
      intro h m hh
      have hh' : (0 : ℝ) < h := by
        have : (0 : ℝ) ≤ ((S : ℝ) + 1) * p :=
          mul_nonneg (by positivity) hp0.le
        push_cast at hh
        linarith
      have h1 : (S : ℝ) * p < h + 1 - p := by
        push_cast at hh; linarith
      have h0 : (S : ℝ) * p < h - p := by
        push_cast at hh; linarith
      have hstep : survExpect p (S + 1) h m
          = p * survExpect p S (h + 1 - p) (m + 1 - p)
            + (1 - p) * survExpect p S (h - p) (m - p) := by
        simp [survExpect, hh']
      rw [hstep, ih h1, ih h0]
      ring

/-- Affine payoff decomposition: the differ loss carries the
`Q(surv)` factor. `E[1_surv * (alpha * m_S + beta)]
  = alpha * E[m_S * 1_surv] + beta * Q(surv)`. -/
theorem payoffExpect_eq {p alpha beta : ℝ} :
    ∀ (S : ℕ) (h m : ℝ),
      payoffExpect p alpha beta S h m
        = alpha * survExpect p S h m + beta * survProb p S h := by
  intro S
  induction S with
  | zero =>
      intro h m
      by_cases hh : 0 < h <;> simp [payoffExpect, survExpect, survProb, hh]
  | succ S ih =>
      intro h m
      by_cases hh : 0 < h
      · have e1 : payoffExpect p alpha beta (S + 1) h m
            = p * payoffExpect p alpha beta S (h + 1 - p) (m + 1 - p)
              + (1 - p) * payoffExpect p alpha beta S (h - p) (m - p) := by
          simp [payoffExpect, hh]
        have e2 : survExpect p (S + 1) h m
            = p * survExpect p S (h + 1 - p) (m + 1 - p)
              + (1 - p) * survExpect p S (h - p) (m - p) := by
          simp [survExpect, hh]
        have e3 : survProb p (S + 1) h
            = p * survProb p S (h + 1 - p)
              + (1 - p) * survProb p S (h - p) := by
          simp [survProb, hh]
        rw [e1, e2, e3, ih (h + 1 - p) (m + 1 - p), ih (h - p) (m - p)]
        ring
      · simp [payoffExpect, survExpect, survProb, hh]

/-- Script-form first-differ inequality, `g <= -1`: after `S` equal
steps and the differ step, expected surviving `m`-mass is at most
`m - (2*p-1) * Q(surv)`; the constant differ loss `2*p-1` is only
incurred on survival to the differ step. -/
theorem differ_payoff_neg_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (S : ℕ) {h m : ℝ} (hh : 0 < h) (hd : p ≤ m - h) :
    payoffExpect p 1 (-(2 * p - 1)) S h m
      ≤ m - (2 * p - 1) * survProb p S h := by
  rw [payoffExpect_eq]
  have hle := survExpect_le hp0 hp1 S hh hd
  linarith

/-- Script-form first-differ inequality, `g = 0`: the differ loss
`(2*p-1) * (m_S + 1 - p)` is affine in the random `m_S`, so
expected surviving `m`-mass after the differ step is at most
`(2-2*p) * m - (2*p-1)*(1-p) * Q(surv)`. -/
theorem differ_payoff_zero_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (S : ℕ) {h m : ℝ} (hh : 0 < h) (hd : p ≤ m - h) :
    payoffExpect p (2 - 2 * p) (-((2 * p - 1) * (1 - p))) S h m
      ≤ (2 - 2 * p) * m - (2 * p - 1) * (1 - p) * survProb p S h := by
  rw [payoffExpect_eq]
  have hle := survExpect_le hp0 hp1 S hh hd
  have hα : (0 : ℝ) ≤ 2 - 2 * p := by linarith
  have := mul_le_mul_of_nonneg_left hle hα
  linarith

#print axioms differ_loss_neg
#print axioms differ_loss_zero
#print axioms differ_loss_pos
#print axioms survExpect_le
#print axioms survExpect_counterexample
#print axioms survExpect_eq_of_certain
#print axioms payoffExpect_eq
#print axioms differ_payoff_neg_le
#print axioms differ_payoff_zero_le

end CollatzConjecture.FirstDifferLoss
