import Mathlib

/-!
Abstract stage-1 algebra for E_peak dc grouped bounds. The concrete
E/fac/dc definitions and their identification with Q(B)/ChartAsk are
explicit caller hypotheses here, not established; no census, theta
pricing or persistence claim.
-/

namespace EPeakDcGroupedBounds

/-- (a) At the minimizing index, `e1 = tau / (4V)` from `tau = 4V e1`. -/
theorem e1_eq {tau V e1 : ℝ} (hV : V ≠ 0) (h : tau = 4 * V * e1) :
    e1 = tau / (4 * V) := by
  field_simp
  linarith [h]

/-- (b) Alpha/beta/w relations from their defining equations. -/
theorem alpha_beta {alpha beta x w D0 G : ℝ} {m s : ℕ}
    (halpha : alpha = beta * x / 2) (hD0 : D0 ≠ 0)
    (hw : w = beta * D0) (hG : G ≠ 0)
    (hbeta : beta = 3 ^ m / (G * 2 ^ s)) :
    alpha = beta * x / 2 ∧ w / D0 = beta ∧
      beta = 3 ^ m / (G * 2 ^ s) := by
  refine ⟨halpha, ?_, hbeta⟩
  field_simp
  linarith [hw]

/-- (c) Grouped bound monotonicity in `h`: replacing `h` by a lower
bound `h0` weakens the stated upper bound when `M / 2^s ≥ 0` and
`r ≤ 4`. The grouped expression bound itself, and the inputs
`cp ≥ w*q`, `0 < D0 - c < D0`, `M * B0 = -C0`, are caller hypotheses. -/
theorem grouped_bound {grouped M C0 h h0 r cp w q D0 c B0 : ℝ} {s : ℕ}
    (hgrouped : grouped ≤ -(M / 2 ^ s) * (2 * C0 + h * (4 - r) / 8))
    (hh : h0 ≤ h) (hr : r ≤ 4) (hM : 0 ≤ M)
    (_hcp : w * q ≤ cp) (_hc : 0 < D0 - c ∧ D0 - c < D0)
    (_hB0 : M * B0 = -C0) :
    grouped ≤ -(M / 2 ^ s) * (2 * C0 + h0 * (4 - r) / 8) := by
  have hscale : (0 : ℝ) ≤ M / 2 ^ s := by positivity
  have hmono : h0 * (4 - r) / 8 ≤ h * (4 - r) / 8 := by
    have : h0 * (4 - r) ≤ h * (4 - r) :=
      mul_le_mul_of_nonneg_right hh (by linarith)
    linarith
  have := mul_le_mul_of_nonneg_left
    (show 2 * C0 + h0 * (4 - r) / 8 ≤ 2 * C0 + h * (4 - r) / 8 by linarith)
    hscale
  linarith [hgrouped, this]

/-- (d) Tau ratio step: if the next tau is at most the candidate value
`3 * tau / 4` (the `i = istar + 1` candidate bound, caller hypothesis),
then `tau_next ≤ 3 * tau / 4`. -/
theorem tau_ratio {tau tauNext candidate : ℝ}
    (hnext : tauNext ≤ candidate) (hcand : candidate = 3 * tau / 4) :
    tauNext ≤ 3 * tau / 4 := by
  linarith [hnext]

/-- Setup range consequences: `G ∈ [1/3, 1]`, `y ∈ [0, 1/4]`, `m ≥ 4`
give positivity used by the beta formula. -/
theorem setup_pos {G y : ℝ} {m : ℕ} (hm : 4 ≤ m)
    (hG : 1 / 3 ≤ G ∧ G ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1 / 4) :
    0 < G ∧ (0 : ℝ) < 3 ^ m ∧ y ≤ 1 / 4 := by
  refine ⟨by linarith [hG.1], by positivity, hy.2⟩

/-- Stage-2 packaging: numeric PosBound and G-tail bounds taken as
explicit hypotheses combine by triangle inequality. -/
theorem stage2_packaging {posBound Km UG C0' : ℝ} {sCont : ℕ}
    (hpos : posBound < Km / 2 ^ (sCont + 8))
    (htail : |UG + C0'| < C0') :
    posBound < Km / 2 ^ (sCont + 8) ∧ |UG| < 2 * C0' := by
  refine ⟨hpos, ?_⟩
  have h1 : |UG| ≤ |UG + C0'| + |C0'| := by
    calc |UG| = |(UG + C0') - C0'| := by ring_nf
      _ ≤ |UG + C0'| + |C0'| := abs_sub _ _
  have h2 : (0 : ℝ) < C0' := lt_of_le_of_lt (abs_nonneg _) htail
  rw [abs_of_pos h2] at h1
  linarith [h1, htail]

end EPeakDcGroupedBounds
