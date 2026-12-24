import Mathlib

/-!
[lean-b] lean-2a25689bc181: abstract q-grid / mu-razor / iso-Gamma /
start-width algebra for SplitMu510, consumer lean-647421c29819.
Abstract finite algebra only: coverage, Gamma for the actual route,
persistence and Q(B) are NOT established here. All constants
exact-checked with Fractions (route at r0 = 325967/1651934).
False forms flagged: route > 1/5 at r0 is FALSE; mu = 101/200 fails
the Gamma razor; start width is min R (R-c) for the one-sided
headroom constraint p + c <= hi (the two-sided intersection would
give R + c for c < 0, a different statement); a zero mean of rotated
offsets does not bound each offset.
-/

namespace CollatzConjecture.SplitMu510QRazor

noncomputable def gammaOf (L r : ℝ) : ℝ := 1 / (1 - L * r)

noncomputable def routeOf (L r : ℝ) : ℝ := 1 / (2 * (1 + gammaOf L r))

theorem route_eq {L r : ℝ} (h1 : L * r ≠ 1) (h2 : L * r ≠ 2) :
    routeOf L r = (1 - L * r) / (2 * (2 - L * r)) := by
  unfold routeOf gammaOf
  have h1' : (1 : ℝ) - L * r ≠ 0 := by
    intro h; apply h1; linarith
  have h2' : (2 : ℝ) - L * r ≠ 0 := by
    intro h; apply h2; linarith
  field_simp [h1', h2']
  rw [show (1 : ℝ) - L * r + 1 = 2 - L * r by ring]
  exact div_self h2'

/-- (1) q-grid criterion: route > q iff r below the exact threshold. -/
theorem route_gt_iff {L r q : ℝ} (hL : 0 < L) (hq : q < 1 / 2)
    (hx : L * r < 1) :
    q < routeOf L r ↔ r < (1 - 4 * q) / (L * (1 - 2 * q)) := by
  have hden : (0 : ℝ) < 2 * (2 - L * r) := by linarith
  have hpos : (0 : ℝ) < L * (1 - 2 * q) := mul_pos hL (by linarith)
  rw [route_eq (ne_of_lt hx) (by linarith), lt_div_iff₀ hden,
    lt_div_iff₀ hpos]
  constructor <;> intro h <;> nlinarith [h]

theorem route_r0 : routeOf (317 / 200) (549 / 2500) = 325967 / 1651934 := by
  unfold routeOf gammaOf
  norm_num

theorem gamma_r0 : gammaOf (317 / 200) (549 / 2500) = 500000 / 325967 := by
  unfold gammaOf
  norm_num

/-- Exact thresholds and margins at r0 = 549/2500 for the q-grid. -/
theorem qgrid_thresholds :
    (1 - 4 * (197 / 1000 : ℝ)) / ((317 / 200) * (1 - 2 * (197 / 1000)))
      = 21200 / 96051
    ∧ (1 - 4 * (1973 / 10000 : ℝ)) / ((317 / 200) * (1 - 2 * (1973 / 10000)))
      = 210800 / 959559
    ∧ (1 - 4 * (19732 / 100000 : ℝ))
        / ((317 / 200) * (1 - 2 * (19732 / 100000))) = 526800 / 2398739
    ∧ (1 - 4 * (1 / 5 : ℝ)) / ((317 / 200) * (1 - 2 * (1 / 5))) = 200 / 951
    ∧ 21200 / 96051 - 549 / 2500 = 268001 / 240127500
    ∧ 210800 / 959559 - 549 / 2500 = 202109 / 2398897500
    ∧ 526800 / 2398739 - (549 / 2500 : ℝ) = 92289 / 5996847500
    ∧ 200 / 951 - (549 / 2500 : ℝ) = -22099 / 2377500 := by
  norm_num

theorem qgrid_at_r0 :
    (197 / 1000 : ℝ) < routeOf (317 / 200) (549 / 2500)
    ∧ (1973 / 10000 : ℝ) < routeOf (317 / 200) (549 / 2500)
    ∧ (19732 / 100000 : ℝ) < routeOf (317 / 200) (549 / 2500)
    ∧ ¬ (1 / 5 : ℝ) < routeOf (317 / 200) (549 / 2500) := by
  rw [route_r0]
  norm_num

/-- (2) Gamma razor criterion in the product L*r. -/
theorem gamma_lt_razor_iff {L r : ℝ} (hx : L * r < 1) :
    gammaOf L r < 15339 / 10000 ↔ L * r < 5339 / 15339 := by
  have hpos : (0 : ℝ) < 1 - L * r := by linarith
  unfold gammaOf
  rw [div_lt_iff₀ hpos]
  constructor <;> intro h <;> nlinarith [h]

/-- Mu-razor: r(mu) = (6-mu)/25, L = 317/200. The razor holds iff mu
stays above 2479778/4862463, i.e. the drop from 51/100 is below
7813/486246300. -/
theorem mu_razor_iff {mu : ℝ}
    (hx : (317 / 200 : ℝ) * ((6 - mu) / 25) < 1) :
    gammaOf (317 / 200) ((6 - mu) / 25) < 15339 / 10000
      ↔ 51 / 100 - mu < 7813 / 486246300 := by
  rw [gamma_lt_razor_iff hx]
  constructor <;> intro h <;> linarith

theorem mu_half_fails :
    ¬ gammaOf (317 / 200) ((6 - 101 / 200) / 25) < 15339 / 10000 := by
  unfold gammaOf
  norm_num

theorem mu_510_passes :
    gammaOf (317 / 200) ((6 - 51 / 100) / 25) < 15339 / 10000 := by
  unfold gammaOf
  norm_num

/-- (3) Iso-Gamma: the product at (L, r0), the compensating L1 for
mu - 1/1000, and the maximal L for the razor at r0. -/
theorem iso_gamma :
    (317 / 200 : ℝ) * (549 / 2500) = 174033 / 500000
    ∧ (174033 / 109820 : ℝ) * ((6 - (51 / 100 - 1 / 1000)) / 25)
      = 174033 / 500000
    ∧ (13347500 / 8421111 : ℝ) * (549 / 2500) = 5339 / 15339
    ∧ gammaOf (13347500 / 8421111) (549 / 2500) = 15339 / 10000 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  unfold gammaOf
  norm_num

/-- (4) Start width: feasible p with lo <= p <= hi and headroom
p + c <= hi form an interval of width min R (R - c), R = hi - lo. -/
theorem start_width {lo hi c : ℝ} :
    min hi (hi - c) - lo = min (hi - lo) (hi - lo - c) := by
  by_cases hc : c ≤ 0
  · rw [min_eq_left (by linarith), min_eq_left (by linarith)]
  · have hc' : 0 < c := lt_of_not_ge hc
    rw [min_eq_right (by linarith), min_eq_right (by linarith)]
    ring

theorem start_width_instances :
    (234 / 25 : ℝ) - (-3373 / 200) = 1049 / 40
    ∧ min (1049 / 40) (1049 / 40 - 1309 / 50) = 9 / 200
    ∧ min (1049 / 40 : ℝ) (1049 / 40 - (-2627 / 100)) = 1049 / 40
    ∧ min (1049 / 40 : ℝ) (1049 / 40 - 1049 / 40) = 0 := by
  norm_num

theorem start_c_eq_R_forces_endpoints {p : ℝ}
    (hlo : -3373 / 200 ≤ p) (hhi : p ≤ 234 / 25)
    (hc : p + 1049 / 40 ≤ 234 / 25) :
    p = -3373 / 200 ∧ p + 1049 / 40 = 234 / 25 := by
  constructor <;> linarith

theorem start_c_gt_R_empty {p c : ℝ} (hc : 1049 / 40 < c)
    (hlo : -3373 / 200 ≤ p) (hhead : p + c ≤ 234 / 25) : False := by
  linarith

/-- (5) Rotation counterexample: zero mean, unbounded offsets. -/
theorem rotation_counterexample :
    ((30 : ℝ) + (-30)) / 2 = 0 ∧ max (30 : ℝ) (-30) = 30
    ∧ ¬ max (30 : ℝ) (-30) ≤ 0 := by
  norm_num

/-- Geometric partial sums: sum + tail = Gamma, tail = Gamma*x^(N+1),
so partial sums lower-bound Gamma for 0 <= x < 1. -/
theorem geom_tail (x : ℝ) (hx : x ≠ 1) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), x ^ k)
      + (1 / (1 - x)) * x ^ (N + 1) = 1 / (1 - x) := by
  have hx' : (1 : ℝ) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  rw [geom_sum_eq hx]
  field_simp
  ring

theorem geom_partial_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), x ^ k) ≤ 1 / (1 - x) := by
  have h := geom_tail x (ne_of_lt hx1) N
  have htail : 0 ≤ (1 / (1 - x)) * x ^ (N + 1) :=
    mul_nonneg (div_nonneg zero_le_one (by linarith)) (pow_nonneg hx0 _)
  linarith

theorem geom_tail_at_r0 (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), (174033 / 500000 : ℝ) ^ k)
      + gammaOf (317 / 200) (549 / 2500) * (174033 / 500000) ^ (N + 1)
      = gammaOf (317 / 200) (549 / 2500) := by
  have h := geom_tail (174033 / 500000 : ℝ) (by norm_num) N
  unfold gammaOf
  norm_num at h ⊢
  linarith [h]

end CollatzConjecture.SplitMu510QRazor
