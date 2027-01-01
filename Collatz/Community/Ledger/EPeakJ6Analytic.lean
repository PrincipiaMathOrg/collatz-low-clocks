import Mathlib

/-!
E_peak `j ≥ 6` analytic bounds (abstract core).

Source part `lean-31e1081ba94a`, notes `n-74fb90f2ae` /
`n-7b3340ebf8` (paper, not Lean-established there).  Regime
`s ≥ 16`, `delta ≥ 2`, `w = Uc/V ≥ 1`, active `j ≥ 6`,
`i = s+2-j ≥ 4`, `q = K*V ≤ 20`.

Proved here, with the gap-line definitions and peak
identification as explicit hypotheses (not reproved):

1. Remainder endpoint: `(32/81)(50/81)/(4-64/(81*656)) =
   410/6723 < 61/1000`, so any `rem` below that endpoint
   majorant (the note's monotonicity step, caller hypothesis)
   satisfies `rem < 61/1000`; with `0 < rem` this gives
   `theta_AE = 3 - 3q/8 + rem` with `0 < rem < 61/1000`.
2. `theta_pair` decomposition algebra: with
   `e2 = x/2 + K/8 + (1-Y)/(2V) - Y*cP/(8V)` and
   `eta = K/2 + 1/4 + (1-Y)/V - Y*cP/(4V)`,
   `eta - e2/2 = (1-x)/4 + 7K/16 + 3(1-Y)/(4V) - 3Y*cP/(16V)`
   exactly; and `1.4925 < theta_pair < 1.57` from
   `theta_pair = 3/2 - 3T/4 + prod` with `0 ≤ T < 1/100` and
   `0 < prod < 66/1000` (the note's product bound, caller
   hypothesis; `T < 1/100`, `Y < 1/100` are the note's inputs).
3. Sign/intrusion: if `exc * V = (theta_pair - theta_AE) *
   factor` with `V > 0`, `factor > 0`, then `exc` and
   `theta_pair - theta_AE` have the same sign (pos/zero/neg
   iff each).  Intrusion `theta_AE > theta_pair` holds iff
   `q < q* := 4 + (8/3)(rem_AE - rem_pair)` exactly — `q = 4`
   is leading-order only — and `|q* - 4| ≤ 131/375` from
   `|rem_AE| ≤ 61/1000`, `|rem_pair| ≤ 7/100`.  Hence
   `q ≥ 4 + 131/375` excludes intrusion outright.

Exclusion content: no EACD intrusion at or above the exact
threshold `q*`, and none at all for `q ≥ 4 + 131/375`, under
the stated regime inputs.  The gap definitions, witness
identification `theta = max(theta_pair, theta_AE)`, the
Q(B)/ChartAsk bridge and both open Collatz steps remain
unproved.
-/

namespace CollatzConjecture.EPeakJ6Analytic

/-- Exact remainder endpoint from the note. -/
theorem rem_endpoint :
    (32 / 81 : ℝ) * (50 / 81) / (4 - 64 / (81 * 656)) = 410 / 6723 := by
  norm_num

theorem rem_endpoint_lt : (410 / 6723 : ℝ) < 61 / 1000 := by norm_num

/-- (1) Remainder bound from the endpoint majorant. -/
theorem rem_lt {rem : ℝ}
    (hmaj : rem ≤ (32 / 81 : ℝ) * (50 / 81) / (4 - 64 / (81 * 656))) :
    rem < 61 / 1000 := by
  rw [rem_endpoint] at hmaj
  linarith [rem_endpoint_lt]

/-- (1) `theta_AE` form with bounded remainder. -/
theorem theta_AE_bounds {q rem theta_AE : ℝ}
    (hform : theta_AE = 3 - 3 * q / 8 + rem)
    (hpos : 0 < rem)
    (hmaj : rem ≤ (32 / 81 : ℝ) * (50 / 81) / (4 - 64 / (81 * 656))) :
    theta_AE = 3 - 3 * q / 8 + rem ∧ 0 < rem ∧ rem < 61 / 1000 :=
  ⟨hform, hpos, rem_lt hmaj⟩

/-- (2) Exact `eta - e2/2` decomposition identity. -/
theorem eta_sub_half_e2 {x K Y V cP : ℝ} (hV : V ≠ 0) :
    (K / 2 + 1 / 4 + (1 - Y) / V - Y * cP / (4 * V)) -
      (x / 2 + K / 8 + (1 - Y) / (2 * V) - Y * cP / (8 * V)) / 2 =
    (1 - x) / 4 + 7 * K / 16 + 3 * (1 - Y) / (4 * V) -
      3 * Y * cP / (16 * V) := by
  field_simp
  ring

/-- (2) `theta_pair` window from the decomposition inputs. -/
theorem theta_pair_window {T prod theta_pair : ℝ}
    (hform : theta_pair = 3 / 2 - 3 * T / 4 + prod)
    (hT0 : 0 ≤ T) (hT : T < 1 / 100)
    (hprod0 : 0 < prod) (hprod : prod < 66 / 1000) :
    14925 / 10000 < theta_pair ∧ theta_pair < 157 / 100 := by
  constructor <;> linarith

/-- (3) Sign of `exc` equals sign of `theta_pair - theta_AE`. -/
theorem exc_sign {exc V factor theta_pair theta_AE : ℝ}
    (hV : 0 < V) (hfac : 0 < factor)
    (hid : exc * V = (theta_pair - theta_AE) * factor) :
    (0 < exc ↔ 0 < theta_pair - theta_AE) ∧
    (exc = 0 ↔ theta_pair - theta_AE = 0) ∧
    (exc < 0 ↔ theta_pair - theta_AE < 0) := by
  have hratio : 0 < factor / V := div_pos hfac hV
  have hexc : exc = (theta_pair - theta_AE) * (factor / V) := by
    field_simp
    linarith [hid]
  rw [hexc]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      by_contra hc
      push_neg at hc
      have : (theta_pair - theta_AE) * (factor / V) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc hratio.le
      linarith
    · intro h; exact mul_pos h hratio
  · constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_right (ne_of_gt hratio)
    · intro h; rw [h]; simp
  · constructor
    · intro h
      by_contra hc
      push_neg at hc
      have : (theta_pair - theta_AE) * (factor / V) ≥ 0 :=
        mul_nonneg hc hratio.le
      linarith
    · intro h; exact mul_neg_of_neg_of_pos h hratio

/-- Exact intrusion threshold. -/
noncomputable def qstar (rem_AE rem_pair : ℝ) : ℝ :=
  4 + (8 / 3) * (rem_AE - rem_pair)

/-- (3) Intrusion iff `q < q*`, exactly. -/
theorem intrusion_iff {q rem_AE rem_pair theta_AE theta_pair : ℝ}
    (hAE : theta_AE = 3 - 3 * q / 8 + rem_AE)
    (hpair : theta_pair = 3 / 2 + rem_pair) :
    theta_pair < theta_AE ↔ q < qstar rem_AE rem_pair := by
  unfold qstar
  constructor <;> intro h <;> linarith

/-- (3) Analytic threshold window `|q* - 4| ≤ 131/375`. -/
theorem qstar_window {rem_AE rem_pair : ℝ}
    (hAE : |rem_AE| ≤ 61 / 1000) (hpair : |rem_pair| ≤ 7 / 100) :
    |qstar rem_AE rem_pair - 4| ≤ 131 / 375 := by
  unfold qstar
  have h1 : |(8 / 3 : ℝ) * (rem_AE - rem_pair)| ≤
      (8 / 3) * (61 / 1000 + 7 / 100) := by
    rw [abs_mul]
    have h2 : |rem_AE - rem_pair| ≤ 61 / 1000 + 7 / 100 :=
      le_trans (abs_sub rem_AE rem_pair) (by linarith [hAE, hpair])
    have h3 : |(8 / 3 : ℝ)| = 8 / 3 := by norm_num
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have h4 : (4 : ℝ) + (8 / 3) * (rem_AE - rem_pair) - 4 =
      (8 / 3) * (rem_AE - rem_pair) := by ring
  rw [h4]
  refine le_trans h1 (by norm_num)

/-- Exclusion: `q ≥ 4 + 131/375` admits no intrusion. -/
theorem no_intrusion_large_q {q rem_AE rem_pair theta_AE theta_pair : ℝ}
    (hAE : theta_AE = 3 - 3 * q / 8 + rem_AE)
    (hpair : theta_pair = 3 / 2 + rem_pair)
    (hAEb : |rem_AE| ≤ 61 / 1000) (hpairb : |rem_pair| ≤ 7 / 100)
    (hq : 4 + 131 / 375 ≤ q) :
    ¬ theta_pair < theta_AE := by
  rw [intrusion_iff hAE hpair]
  have hw := qstar_window hAEb hpairb
  have : qstar rem_AE rem_pair ≤ 4 + 131 / 375 := by
    have := (abs_le.mp hw).2
    linarith
  linarith

end CollatzConjecture.EPeakJ6Analytic
