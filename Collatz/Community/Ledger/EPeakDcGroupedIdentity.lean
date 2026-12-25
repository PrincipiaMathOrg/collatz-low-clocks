import Mathlib

/-!
Abstract stage-1 algebra for the E_peak dc grouped identity. Concrete
E/fac/dc definitions and identification with Q(B)/ChartAsk are explicit
caller hypotheses, not established; no census/theta/persistence claim.
-/

namespace EPeakDcGroupedIdentity

/-- (a) `M * (fac0 - h0 * (4 - r)) = -C0` from the two defining
relations `M * fac0 = -C0 + M * h0 * (4 - r)`. -/
theorem fac_identity {M fac0 h0 r C0 : ℝ}
    (h : M * fac0 = -C0 + M * h0 * (4 - r)) :
    M * (fac0 - h0 * (4 - r)) = -C0 := by
  have : M * (fac0 - h0 * (4 - r)) = M * fac0 - M * h0 * (4 - r) := by ring
  linarith [h, this]

/-- (b) Alpha and scaled identities from defining equations. -/
theorem alpha_scaled {alpha M D0 G q : ℝ} {m s : ℕ}
    (halpha : alpha = M / 2 ^ (s - 1))
    (hD0 : D0 ≠ 0) (hG : G ≠ 0)
    (hscale : (3 / 4 : ℝ) ^ s = D0 * (3 ^ m / (G * 2 ^ s)))
    (hq : 3 ^ m * q / G = 2 * M + 1 / 8) :
    alpha = M / 2 ^ (s - 1) ∧
      (3 / 4 : ℝ) ^ s / D0 = 3 ^ m / (G * 2 ^ s) ∧
      3 ^ m * q / G = 2 * M + 1 / 8 := by
  refine ⟨halpha, ?_, hq⟩
  rw [div_eq_iff hD0, mul_comm]
  exact hscale

/-- (c) Grouped identity and Extra nonnegativity: if
`grouped = -Main - Extra` and Extra is a sum of nonnegative terms
(with `delta > 0`, `u ∈ [0,1)`, `h0 > 0` giving the signs), then
`grouped ≤ -Main`. -/
theorem grouped_le {grouped Main Extra delta u h0 A B : ℝ}
    (hgrouped : grouped = -Main - Extra)
    (hExtra : Extra = delta * A + h0 * u * B)
    (hdelta : 0 < delta) (hu : 0 ≤ u ∧ u < 1) (hh0 : 0 < h0)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    grouped = -Main - Extra ∧ 0 ≤ Extra ∧ grouped ≤ -Main := by
  have hnonneg : 0 ≤ Extra := by
    rw [hExtra]
    exact add_nonneg (mul_nonneg hdelta.le hA)
      (mul_nonneg (mul_nonneg hh0.le hu.1) hB)
  exact ⟨hgrouped, hnonneg, by linarith [hgrouped, hnonneg]⟩

/-- (d) Extra lower-bound factor: the bracket
`(3e/2)*(2M+1/8) + h0*3^m*delta/G + h0*(2M+1/8)*u` is nonnegative
under the stated sign conditions, so any nonnegative multiple of it
lower-bounds Extra when Extra dominates that multiple. -/
theorem extra_lower {Extra e M h0 delta G u scale : ℝ} {m : ℕ}
    (hExtra : Extra ≥ scale *
      ((3 * e / 2) * (2 * M + 1 / 8) + h0 * 3 ^ m * delta / G +
        h0 * (2 * M + 1 / 8) * u))
    (he : 0 ≤ e) (hM : 0 ≤ M) (hh0 : 0 < h0)
    (hdelta : 0 < delta) (hG : 0 < G) (hu : 0 ≤ u)
    (hscale : 0 ≤ scale) :
    0 ≤ Extra := by
  have hbracket : 0 ≤ (3 * e / 2) * (2 * M + 1 / 8) +
      h0 * 3 ^ m * delta / G + h0 * (2 * M + 1 / 8) * u := by
    have h1 : (0 : ℝ) ≤ (3 * e / 2) * (2 * M + 1 / 8) := by positivity
    have h2 : (0 : ℝ) ≤ h0 * 3 ^ m * delta / G := by positivity
    have h3 : (0 : ℝ) ≤ h0 * (2 * M + 1 / 8) * u := by positivity
    linarith
  have := mul_nonneg hscale hbracket
  linarith [hExtra, this]

/-- Stage-2 packaging: exact interval-box bound
`Pos_ub / (Main + Extra) < 1` taken as hypothesis gives
`Pos_ub < Main + Extra` when the denominator is positive. -/
theorem stage2_ratio {posUb Main Extra : ℝ}
    (hden : 0 < Main + Extra)
    (hratio : posUb / (Main + Extra) < 1) :
    posUb < Main + Extra := by
  rwa [div_lt_one hden] at hratio

end EPeakDcGroupedIdentity
