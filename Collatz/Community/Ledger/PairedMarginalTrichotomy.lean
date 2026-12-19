import Mathlib

/-! Paired marginal sign and feasibility trichotomy algebra
(thinking-f delegate lean-fc0a36e9b2ea).

CORRECTION to the delegate statement: the marginal sign claim
"reducing sa increases sd_u^2 iff h < 2*(rho*sd - sa) when
sa < rho*sd" is false. Counterexample sa=0, sd=rho=1, h=10:
the difference is +120 > 0 while h < 2 is false. The exact
identity gives difference = h*(h - 2*(sa - rho*sd)), so for
h > 0 the increase holds iff h > 2*(sa - rho*sd); in
particular when sa <= rho*sd every h > 0 increases it (the
quadratic term dominates any first-order intuition).

The trichotomy statements are as delegated. Persistence and
any mu value are NOT established here; this is abstract
finite algebra for paired readout design only. -/

namespace CollatzConjecture.PairedMarginalTrichotomy

/-- Feasibility ratio exceeds 1 iff the sd gap exceeds B. -/
theorem ratio_gt_one_iff {sa sd B : ℝ} (hsa : 0 < sa) (hsd : 0 < sd)
    (hB : 0 ≤ B) :
    1 < (sa ^ 2 + sd ^ 2 - B ^ 2) / (2 * sa * sd) ↔ |sa - sd| > B := by
  have hpos : (0 : ℝ) < 2 * sa * sd := by positivity
  rw [lt_div_iff₀ hpos]
  have key : B ^ 2 < (sa - sd) ^ 2 ↔ |sa - sd| > B := by
    rw [sq_lt_sq, abs_of_nonneg hB]
  constructor
  · intro h
    apply key.mp
    nlinarith [h]
  · intro h
    have h2 := key.mpr h
    nlinarith [h2]

/-- Feasibility ratio is below -1 iff sa + sd < B. -/
theorem ratio_lt_neg_one_iff {sa sd B : ℝ} (hsa : 0 < sa) (hsd : 0 < sd)
    (hB : 0 ≤ B) :
    (sa ^ 2 + sd ^ 2 - B ^ 2) / (2 * sa * sd) < -1 ↔ sa + sd < B := by
  have hpos : (0 : ℝ) < 2 * sa * sd := by positivity
  rw [div_lt_iff₀ hpos]
  have key : (sa + sd) ^ 2 < B ^ 2 ↔ sa + sd < B := by
    rw [sq_lt_sq, abs_of_nonneg hB,
      abs_of_nonneg (add_nonneg hsa.le hsd.le)]
  constructor
  · intro h
    apply key.mp
    nlinarith [h]
  · intro h
    have h2 := key.mpr h
    nlinarith [h2]

/-- Middle case: ratio in [-1, 1] iff both guards hold. -/
theorem ratio_mem_iff {sa sd B : ℝ} (hsa : 0 < sa) (hsd : 0 < sd)
    (hB : 0 ≤ B) :
    (-1 ≤ (sa ^ 2 + sd ^ 2 - B ^ 2) / (2 * sa * sd) ∧
      (sa ^ 2 + sd ^ 2 - B ^ 2) / (2 * sa * sd) ≤ 1) ↔
    (|sa - sd| ≤ B ∧ B ≤ sa + sd) := by
  have h1 := ratio_gt_one_iff hsa hsd hB
  have h2 := ratio_lt_neg_one_iff hsa hsd hB
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · by_contra h
      push_neg at h
      exact absurd (h1.mpr h) (not_lt.mpr hhi)
    · by_contra h
      push_neg at h
      exact absurd (h2.mpr h) (not_lt.mpr hlo)
  · rintro ⟨hgap, hsum⟩
    constructor
    · by_contra h
      push_neg at h
      exact absurd hsum (not_le.mpr (h2.mp h))
    · by_contra h
      push_neg at h
      exact absurd hgap (not_le.mpr (h1.mp h))

/-- Exact marginal identity in sa. -/
theorem marginal_identity (sa sd rho h : ℝ) :
    (sa - h) ^ 2 + sd ^ 2 - 2 * rho * (sa - h) * sd
      - (sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd)
    = h ^ 2 - 2 * h * (sa - rho * sd) := by ring

/-- Corrected exact sign: reducing sa by h > 0 increases the
paired variance iff h > 2*(sa - rho*sd). -/
theorem marginal_increases_iff {sa sd rho h : ℝ} (hh : 0 < h) :
    0 < (sa - h) ^ 2 + sd ^ 2 - 2 * rho * (sa - h) * sd
      - (sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd)
    ↔ 2 * (sa - rho * sd) < h := by
  rw [marginal_identity]
  have hfact : h ^ 2 - 2 * h * (sa - rho * sd)
      = h * (h - 2 * (sa - rho * sd)) := by ring
  rw [hfact, mul_pos_iff_of_pos_left hh]
  constructor <;> intro hlt <;> linarith

/-- In particular, if sa <= rho*sd then every h > 0 increases it. -/
theorem marginal_increases_of_le {sa sd rho h : ℝ} (hh : 0 < h)
    (hle : sa ≤ rho * sd) :
    0 < (sa - h) ^ 2 + sd ^ 2 - 2 * rho * (sa - h) * sd
      - (sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd) := by
  rw [marginal_increases_iff hh]
  linarith

/-- Exact marginal identity in sd (symmetric). -/
theorem marginal_identity_sd (sa sd rho h : ℝ) :
    sa ^ 2 + (sd - h) ^ 2 - 2 * rho * sa * (sd - h)
      - (sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd)
    = h ^ 2 - 2 * h * (sd - rho * sa) := by ring

/-- Corrected exact sign in sd. -/
theorem marginal_increases_sd_iff {sa sd rho h : ℝ} (hh : 0 < h) :
    0 < sa ^ 2 + (sd - h) ^ 2 - 2 * rho * sa * (sd - h)
      - (sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd)
    ↔ 2 * (sd - rho * sa) < h := by
  rw [marginal_identity_sd]
  have hfact : h ^ 2 - 2 * h * (sd - rho * sa)
      = h * (h - 2 * (sd - rho * sa)) := by ring
  rw [hfact, mul_pos_iff_of_pos_left hh]
  constructor <;> intro hlt <;> linarith

/-- Counterexample to the delegate's stated marginal iff:
sa=0, sd=rho=1, h=10 increases by 120, yet h < 2*(rho*sd-sa)
is false. -/
theorem stated_marginal_iff_counterexample :
    ¬ ((0 : ℝ) < (0 - 10) ^ 2 + 1 ^ 2 - 2 * 1 * (0 - 10) * 1
        - (0 ^ 2 + 1 ^ 2 - 2 * 1 * 0 * 1)
      ↔ (10 : ℝ) < 2 * (1 * 1 - 0)) := by norm_num

end CollatzConjecture.PairedMarginalTrichotomy
