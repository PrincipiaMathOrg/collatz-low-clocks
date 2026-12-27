import Mathlib

namespace CollatzConjecture.ThresholdInversion

/- Abstract conditional core for lean-002d693f4e58
(threshold inversion / sensitivity / prefix-average, SplitMu510).

`Gamma L r = 1 / (1 - L * r)`, `route G = 1 / (2 * (1 + G))`
(source note n-e7450aac2e), `L = 317 / 200`, `r0 = 549 / 2500`.
Exact rational values below were verified in Python `Fraction`s
before formalizing.  Persistence, coverage, and the per-return
inequality are explicit unproved links; no unconditional Gamma
claim is made.  In particular `Gamma (317/200) r0 < 3 / 2` and
`route (Gamma (317/200) r0) > 1 / 5` are both FALSE: the
`1.5339` value must not be rounded down to `3 / 2`. -/

/-- The consumer Gamma function. -/
noncomputable def Gamma (L r : ℝ) : ℝ := 1 / (1 - L * r)

/-- The consumer route value as a function of Gamma. -/
noncomputable def route (G : ℝ) : ℝ := 1 / (2 * (1 + G))

theorem gamma_r0 : Gamma (317 / 200) (549 / 2500) = 500000 / 325967 := by
  norm_num [Gamma]

theorem route_r0 :
    route (Gamma (317 / 200) (549 / 2500)) = 325967 / 1651934 := by
  norm_num [route, Gamma]

theorem gamma_lt_three_half_iff {r : ℝ} (hr : r < 200 / 317) :
    Gamma (317 / 200) r < 3 / 2 ↔ r < 200 / 951 := by
  have hden : 0 < 1 - 317 / 200 * r := by linarith
  unfold Gamma
  rw [div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

theorem gamma_r0_not_lt_three_half :
    ¬ Gamma (317 / 200) (549 / 2500) < 3 / 2 := by
  rw [gamma_lt_three_half_iff (by norm_num)]
  norm_num

theorem r0_excess : 549 / 2500 - 200 / 951 = 22099 / 2377500 := by
  norm_num

theorem route_gt_iff {G : ℝ} (hG : 0 < G) :
    1 / 5 < route G ↔ G < 3 / 2 := by
  unfold route
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (1 + G))]
  constructor <;> intro h <;> linarith

theorem route_r0_not_gt :
    ¬ 1 / 5 < route (Gamma (317 / 200) (549 / 2500)) := by
  rw [route_gt_iff (by norm_num [Gamma])]
  exact gamma_r0_not_lt_three_half

theorem gamma_lt_15339_iff {r : ℝ} (hr : r < 200 / 317) :
    Gamma (317 / 200) r < 15339 / 10000 ↔ r < 1067800 / 4862463 := by
  have hden : 0 < 1 - 317 / 200 * r := by linarith
  unfold Gamma
  rw [div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

theorem razor_margin :
    1067800 / 4862463 - 549 / 2500 = 7813 / 12156157500 := by
  norm_num

theorem gamma_mu_iff {mu : ℝ} (hmu0 : 0 ≤ mu) (hmu6 : mu ≤ 6) :
    Gamma (317 / 200) ((6 - mu) / 25) < 3 / 2 ↔ mu > 706 / 951 := by
  rw [gamma_lt_three_half_iff (by linarith)]
  constructor <;> intro h <;> linarith

theorem gamma_L_r0_iff {L : ℝ} (hL : L < 2500 / 549) :
    Gamma L (549 / 2500) < 3 / 2 ↔ L < 2500 / 1647 := by
  have hden : 0 < 1 - L * (549 / 2500) := by linarith
  unfold Gamma
  rw [div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

theorem gamma_sensitivity {L r h : ℝ}
    (h1 : 1 - L * r ≠ 0) (h2 : 1 - L * (r + h) ≠ 0) :
    Gamma L (r + h) - Gamma L r
      = L * h / ((1 - L * r) * (1 - L * (r + h))) := by
  unfold Gamma
  field_simp
  ring

theorem phi_range_width :
    234 / 25 - (-3373 / 200) = 1049 / 40 := by norm_num

/-- A per-return cost above `R = 1049 / 40` is impossible when
`Phi` stays in its stated range. -/
theorem c_le_R {c phi_m phi_land : ℝ}
    (hm_lo : -3373 / 200 ≤ phi_m) (hm_hi : phi_m ≤ 234 / 25)
    (hl_lo : -3373 / 200 ≤ phi_land) (hl_hi : phi_land ≤ 234 / 25)
    (h : c + phi_land - phi_m ≤ 0) :
    c ≤ 1049 / 40 := by linarith

/-- A per-return cost below `-R` automatically satisfies the
per-return inequality for every in-range `Phi` pair. -/
theorem c_lt_neg_R_auto {c phi_m phi_land : ℝ}
    (hm_lo : -3373 / 200 ≤ phi_m) (hm_hi : phi_m ≤ 234 / 25)
    (hl_lo : -3373 / 200 ≤ phi_land) (hl_hi : phi_land ≤ 234 / 25)
    (hc : c < -1049 / 40) :
    c + phi_land - phi_m < 0 := by linarith

/-- Slack of one return: potential drop minus cost. -/
def slack (c phi_m phi_land : ℝ) : ℝ := phi_m - phi_land - c

theorem slack_sum_identity (Phi c : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, slack (c i) (Phi i) (Phi (i + 1))
      = Phi 0 - Phi k - ∑ i ∈ Finset.range k, c i := by
  induction k with
  | zero => simp [slack]
  | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      unfold slack
      ring

/-- Prefix-average decay: an average bound only, not a uniform
per-return bound. -/
theorem prefix_avg_le {c : ℕ → ℝ} {k : ℕ} (hk : 0 < k)
    (hsum : ∑ i ∈ Finset.range k, c i ≤ 1049 / 40) :
    (∑ i ∈ Finset.range k, c i) / k ≤ (1049 / 40) / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr hk'.le)

theorem prefix_avg_values :
    (1049 / 40 : ℝ) / 1 = 1049 / 40
      ∧ (1049 / 40 : ℝ) / 10 = 1049 / 400
      ∧ (1049 / 40 : ℝ) / 100 = 1049 / 4000
      ∧ (1049 / 40 : ℝ) / 1000 = 1049 / 40000 := by
  norm_num

end CollatzConjecture.ThresholdInversion
