import Mathlib

/-
Zero sleeve tradeoff gaps (abstract) for the part
"Zero sleeve tradeoff gaps" (lean-63df3856628e).

Goal text: "Formalize gap formulas and tradeoff.  Why: Original
support toward noDivergentOrbit/noNontrivialCycle Row314 callbacks."

Honest scope: the concrete zero-sleeve gap definitions from the
source part are not attached.  This file formalizes the abstract
gap arithmetic: for a split point `s` in a sleeve `[0, L]`, the two
gaps `g₁ = s`, `g₂ = L - s` satisfy `g₁ + g₂ = L` (gap formula),
the tradeoff (increasing `s` increases `g₁` and decreases `g₂` by
the same amount), the min-max bound `max g₁ g₂ ≥ L / 2` with
equality only at the midpoint, and the product bound
`g₁ * g₂ ≤ (L/2)^2`.  Identification with the sleeve remains
unproved; no callback is discharged.
-/

namespace CollatzConjecture.ZeroSleeveTradeoffGaps

/-- Left gap at split `s`. -/
def gapLeft (s : ℝ) : ℝ := s

/-- Right gap at split `s` in sleeve length `L`. -/
def gapRight (L s : ℝ) : ℝ := L - s

/-- Gap formula: the two gaps sum to the sleeve length. -/
theorem gap_add (L s : ℝ) : gapLeft s + gapRight L s = L := by
  simp [gapLeft, gapRight]

/-- Tradeoff: moving the split by `δ` transfers exactly `δ` from
the right gap to the left gap. -/
theorem gap_tradeoff (L s δ : ℝ) :
    gapLeft (s + δ) = gapLeft s + δ ∧
      gapRight L (s + δ) = gapRight L s - δ :=
  ⟨by simp [gapLeft], by simp [gapRight]; ring⟩

/-- Both gaps are nonnegative exactly for splits inside the sleeve. -/
theorem gaps_nonneg_iff {L s : ℝ} :
    0 ≤ gapLeft s ∧ 0 ≤ gapRight L s ↔ 0 ≤ s ∧ s ≤ L := by
  simp only [gapLeft, gapRight]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

/-- Min-max gap bound: the larger gap is at least half the sleeve. -/
theorem max_gap_ge (L s : ℝ) :
    L / 2 ≤ max (gapLeft s) (gapRight L s) := by
  have h := gap_add L s
  have h1 : gapLeft s ≤ max (gapLeft s) (gapRight L s) :=
    le_max_left _ _
  have h2 : gapRight L s ≤ max (gapLeft s) (gapRight L s) :=
    le_max_right _ _
  linarith

/-- The smaller gap is at most half the sleeve. -/
theorem min_gap_le (L s : ℝ) :
    min (gapLeft s) (gapRight L s) ≤ L / 2 := by
  have h := gap_add L s
  have h1 : min (gapLeft s) (gapRight L s) ≤ gapLeft s :=
    min_le_left _ _
  have h2 : min (gapLeft s) (gapRight L s) ≤ gapRight L s :=
    min_le_right _ _
  linarith

/-- Equality in the min-max bound only at the midpoint. -/
theorem max_gap_eq_iff {L s : ℝ} :
    max (gapLeft s) (gapRight L s) = L / 2 ↔ s = L / 2 := by
  constructor
  · intro h
    have h1 : gapLeft s ≤ L / 2 := by
      rw [← h]; exact le_max_left _ _
    have h2 : gapRight L s ≤ L / 2 := by
      rw [← h]; exact le_max_right _ _
    simp [gapLeft, gapRight] at h1 h2
    linarith
  · intro h
    rw [h]
    simp [gapLeft, gapRight]

/-- Product bound: `g₁ * g₂ ≤ (L/2)^2`, equality at the midpoint. -/
theorem gap_mul_le (L s : ℝ) :
    gapLeft s * gapRight L s ≤ (L / 2) ^ 2 := by
  simp [gapLeft, gapRight]
  have h : (0 : ℝ) ≤ (s - L / 2) ^ 2 := sq_nonneg _
  nlinarith [h]

/-- Weighted tradeoff: for weights `w₁ w₂ > 0`, the weighted gap
sum is minimized at an endpoint unless `w₁ = w₂`; precisely its
slope in `s` is `w₁ - w₂`. -/
theorem weighted_gap_slope (L s δ w₁ w₂ : ℝ) :
    (w₁ * gapLeft (s + δ) + w₂ * gapRight L (s + δ))
      = (w₁ * gapLeft s + w₂ * gapRight L s) + (w₁ - w₂) * δ := by
  simp [gapLeft, gapRight]
  ring

end CollatzConjecture.ZeroSleeveTradeoffGaps
