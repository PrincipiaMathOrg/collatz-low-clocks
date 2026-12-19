import Mathlib

/-!
Calibration finite algebra guards (thinking-f), abstract two-group core.

Exact rational examples showing: g-formula = IPW under positivity,
with a width-`1/2` non-identification interval when a half-mass
stratum has zero treatment probability; Murphy Brier decomposition
with scaled Brier `21/25` despite every group miscalibrated;
calibration-in-the-large exact while the linear calibration slope
is `1/4` (reverse slope `4`); IDI `+3/25` rewarding the model with
worse Brier; and Hosmer-Lemeshow `320/9` split versus `0` merged.

Honest scope: abstract finite algebra only.  Persistence, uniform
floors, StepOnS, and any census/phase-class instantiation are not
established here.
-/

namespace CollatzConjecture.CalibrationFiniteAlgebra

/-- Two equal-mass groups: Brier score from forecasts `p` and
observed frequencies `o`. -/
def brier2 (p0 p1 o0 o1 : ℚ) : ℚ :=
  (o0 * (1 - p0) ^ 2 + (1 - o0) * p0 ^ 2 +
    o1 * (1 - p1) ^ 2 + (1 - o1) * p1 ^ 2) / 2

/-- Murphy reliability term, two equal-mass groups. -/
def reliability2 (p0 p1 o0 o1 : ℚ) : ℚ :=
  ((p0 - o0) ^ 2 + (p1 - o1) ^ 2) / 2

/-- Murphy resolution term around prevalence `π`, two equal-mass groups. -/
def resolution2 (o0 o1 π : ℚ) : ℚ :=
  ((o0 - π) ^ 2 + (o1 - π) ^ 2) / 2

/-- Linear regression slope of `o` on `p`, two equal-mass groups. -/
def slope2 (p0 p1 o0 o1 : ℚ) : ℚ :=
  (((p0 - (p0 + p1) / 2) * (o0 - (o0 + o1) / 2) +
    (p1 - (p0 + p1) / 2) * (o1 - (o0 + o1) / 2)) / 2) /
  (((p0 - (p0 + p1) / 2) ^ 2 + (p1 - (p0 + p1) / 2) ^ 2) / 2)

/-- Discrimination slope: mean forecast in events minus mean
forecast in non-events, two equal-mass groups. -/
def discriminationSlope2 (p0 p1 o0 o1 : ℚ) : ℚ :=
  (o0 * p0 + o1 * p1) / (o0 + o1) -
    ((1 - o0) * p0 + (1 - o1) * p1) / (2 - o0 - o1)

/-- One Hosmer-Lemeshow group contribution. -/
def hlTerm (n O E : ℚ) : ℚ := (O - E) ^ 2 / (E * (1 - E / n))

/-- (1) g-formula and IPW both equal `1/2` under positivity;
positivity-failure interval width is `1/2`. -/
theorem gformula_ipw :
    (1 / 2 : ℚ) * 0 + (1 / 2) * 1 = 1 / 2 ∧
    (1 / 2 : ℚ) * (1 / 4) * 1 / (1 / 4) = 1 / 2 ∧
    (1 / 2 : ℚ) * 1 - (1 / 2) * 0 = 1 / 2 := by
  norm_num

/-- (2) Murphy decomposition: BS = REL = `1/25`, RES = UNC = `1/4`,
BS = REL - RES + UNC, scaled Brier/IPA = `21/25`. -/
theorem murphy_brier :
    brier2 (1 / 5) (4 / 5) 0 1 = 1 / 25 ∧
    reliability2 (1 / 5) (4 / 5) 0 1 = 1 / 25 ∧
    resolution2 0 1 (1 / 2) = 1 / 4 ∧
    brier2 (1 / 5) (4 / 5) 0 1 =
      reliability2 (1 / 5) (4 / 5) 0 1 - resolution2 0 1 (1 / 2) + 1 / 4 ∧
    1 - brier2 (1 / 5) (4 / 5) 0 1 / (1 / 4) = 21 / 25 := by
  norm_num [brier2, reliability2, resolution2]

/-- (3) CITL exact (both means `1/2`), calibration slope `1/4`
with line `o = 3/8 + p/4`, reverse slope `4`. -/
theorem citl_slope :
    ((1 / 10 : ℚ) + 9 / 10) / 2 = 1 / 2 ∧
    ((2 / 5 : ℚ) + 3 / 5) / 2 = 1 / 2 ∧
    slope2 (1 / 10) (9 / 10) (2 / 5) (3 / 5) = 1 / 4 ∧
    (1 / 2 : ℚ) - slope2 (1 / 10) (9 / 10) (2 / 5) (3 / 5) * (1 / 2) = 3 / 8 ∧
    slope2 (2 / 5) (3 / 5) (1 / 10) (9 / 10) = 4 := by
  norm_num [slope2]

/-- (4) IDI: model A (`p = o`) slope `1/25`, Brier `6/25`;
model B slope `4/25`, Brier `33/100`; IDI `= 3/25` despite worse Brier. -/
theorem idi_rewards_worse :
    discriminationSlope2 (2 / 5) (3 / 5) (2 / 5) (3 / 5) = 1 / 25 ∧
    brier2 (2 / 5) (3 / 5) (2 / 5) (3 / 5) = 6 / 25 ∧
    discriminationSlope2 (1 / 10) (9 / 10) (2 / 5) (3 / 5) = 4 / 25 ∧
    brier2 (1 / 10) (9 / 10) (2 / 5) (3 / 5) = 33 / 100 ∧
    discriminationSlope2 (1 / 10) (9 / 10) (2 / 5) (3 / 5) -
      discriminationSlope2 (2 / 5) (3 / 5) (2 / 5) (3 / 5) = 3 / 25 ∧
    brier2 (2 / 5) (3 / 5) (2 / 5) (3 / 5) <
      brier2 (1 / 10) (9 / 10) (2 / 5) (3 / 5) := by
  norm_num [discriminationSlope2, brier2]

/-- (5) Hosmer-Lemeshow: split `320/9`, merged `0`;
split E/O ratios `5` and `5/9`, merged E/O `1`. -/
theorem hosmer_lemeshow_grouping :
    hlTerm 10 5 1 + hlTerm 10 5 9 = 320 / 9 ∧
    hlTerm 20 10 10 = 0 ∧
    (5 : ℚ) / 1 = 5 ∧ (5 : ℚ) / 9 = 5 / 9 ∧ (10 : ℚ) / 10 = 1 := by
  norm_num [hlTerm]

end CollatzConjecture.CalibrationFiniteAlgebra
