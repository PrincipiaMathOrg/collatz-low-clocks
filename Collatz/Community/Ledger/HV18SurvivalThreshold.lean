import Collatz.Community.Ledger.HV18Termination

/-!
# The sharper survival-exponent consumer for actual HV18 shells

Mathematical source: @svenullrich, findings n-87390e4883 (2026-12-03),
source-side criterion and its exponent remark. Formalization: GPT-6.1-Sol.
This extends the existing reduction of @Robertboy18; it proves no uniform
survival estimate and no unconditional shell emptiness or Collatz statement.
-/

set_option maxHeartbeats 1000000

namespace CollatzConjecture.HV18SurvivalThreshold

open RestrictedMinima RestrictedMinima.Letter RestrictedMinimaRunBounds
open RestrictedMinimaPotential

/-- Binary cost never exceeds three halves of the ternary cost. -/
theorem twice_binaryCost_le_three_ternaryCost (W : List Letter) :
    2 * binaryCost W ≤ 3 * ternaryCost W := by
  induction W with
  | nil => simp [binaryCost, ternaryCost]
  | cons l W ih =>
    cases l <;> simp only [binaryCost, ternaryCost, bcost, tcost] <;> omega

/-- Logarithmic form of the existing affine lower growth bound. -/
theorem path_log_growth {W : List Letter} {w u : ℕ}
    (h : Path W w u) (hw : 0 < w) :
    Real.log (w : ℝ) + (ternaryCost W : ℝ) * Real.log 3 ≤
      Real.log (u : ℝ) + (binaryCost W : ℝ) * Real.log 2 := by
  have hu : 0 < u := hw.trans_le (path_le h)
  have hc : (3 : ℝ) ^ ternaryCost W * w ≤ 2 ^ binaryCost W * u := by
    exact_mod_cast path_pow_le h
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 3 ^ ternaryCost W * w) hc
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  linarith

/-- A uniform logarithmic survival bound, still an explicit open hypothesis. -/
def LogSurvivalBound (α B : ℝ) : Prop :=
  ∀ (W : List Letter) (w u : ℕ), 0 < w → Path W w u →
    (binaryCost W : ℝ) * Real.log 2 ≤ B + α * Real.log (w : ℝ)

/-- Positive exactly for the usable exponents, about α < 3.8869. -/
noncomputable def survivalSlope (α : ℝ) : ℝ :=
  (4 + 6 * α) * Real.log 3 - 15 * (α - 1) * Real.log 2

private theorem log_three_gt_three_halves_log_two :
    (3 / 2 : ℝ) * Real.log 2 < Real.log 3 := by
  have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 3)
    (by norm_num : (2 : ℝ) ^ 3 < 3 ^ 2)
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  linarith

/-- Exact cost elimination. It retains the same ternary cost in the growth and
depth inequalities rather than bounding the two independently. -/
theorem source_budget {α B L K t d : ℝ}
    (hα : 1 ≤ α)
    (hd : 2 * d ≤ 3 * t)
    (hdeep : 5 * K * Real.log 2 ≤ 2 * t * Real.log 3)
    (hsource : L + t * Real.log 3 < (K + 1 + d) * Real.log 2)
    (hsurvive : (K + d) * Real.log 2 ≤ B + α * L) :
    survivalSlope α * K * Real.log 2 <
      4 * Real.log 3 * (B + α * Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hαpos : 0 < α := by linarith
  have hscale := mul_lt_mul_of_pos_left hsource hαpos
  have hrough : α * t * Real.log 3 - (α - 1) * d * Real.log 2 -
      (α - 1) * K * Real.log 2 < B + α * Real.log 2 := by
    nlinarith
  have hcost := mul_le_mul_of_nonneg_left hd
    (mul_nonneg (sub_nonneg.mpr hα) hl2.le)
  let r := 2 * α * Real.log 3 - 3 * (α - 1) * Real.log 2
  have hr : 0 < r := by
    have hh := mul_pos hαpos
      (sub_pos.mpr log_three_gt_three_halves_log_two)
    dsimp [r]
    nlinarith
  have hlinear : r * t - 2 * (α - 1) * K * Real.log 2 <
      2 * (B + α * Real.log 2) := by
    dsimp [r]
    nlinarith
  calc
    survivalSlope α * K * Real.log 2 =
        r * (5 * K * Real.log 2) -
          4 * (α - 1) * Real.log 3 * K * Real.log 2 := by
      dsimp [survivalSlope, r]
      ring
    _ ≤ r * (2 * t * Real.log 3) -
          4 * (α - 1) * Real.log 3 * K * Real.log 2 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hdeep hr.le) _
    _ = 2 * Real.log 3 *
          (r * t - 2 * (α - 1) * K * Real.log 2) := by ring
    _ < 2 * Real.log 3 * (2 * (B + α * Real.log 2)) :=
      mul_lt_mul_of_pos_left hlinear (by positivity)
    _ = 4 * Real.log 3 * (B + α * Real.log 2) := by ring

/-- The bound applies to actual joint shells, retaining both their native
forward and deep backward qualifications. -/
theorem jointShell_budget {α B : ℝ} (hα : 1 ≤ α)
    (hS : LogSurvivalBound α B) {K u : ℕ} (hJ : JointShell K u) :
    survivalSlope α * (K : ℝ) * Real.log 2 <
      4 * Real.log 3 * (B + α * Real.log 2) := by
  obtain ⟨_hlo, hhi, ⟨F, v, hF, hKF⟩, V, w, hw, hV, hdeep⟩ := hJ
  have hu : 0 < u := hw.trans_le (path_le hV)
  have hg := path_log_growth hV hw
  have hupper : Real.log (u : ℝ) < ((K : ℝ) + 1) * Real.log 2 := by
    have hcast : (u : ℝ) < 2 ^ (K + 1) := by exact_mod_cast hhi
    have hh := Real.log_lt_log (by exact_mod_cast hu) hcast
    rw [Real.log_pow] at hh
    push_cast at hh
    exact hh
  have hsource : Real.log (w : ℝ) + (ternaryCost V : ℝ) * Real.log 3 <
      ((K : ℝ) + 1 + binaryCost V) * Real.log 2 := by linarith
  have hcost : 2 * (binaryCost V : ℝ) ≤ 3 * (ternaryCost V : ℝ) := by
    exact_mod_cast twice_binaryCost_le_three_ternaryCost V
  have hdepth : 5 * (K : ℝ) * Real.log 2 ≤ 2 * (ternaryCost V : ℝ) * Real.log 3 := by
    have hh := (deep_iff_log K (ternaryCost V)).mp hdeep
    linarith
  have hsurvive := hS (V ++ F) w v hw
    (RestrictedMinimaPotential.path_append hV hF)
  rw [HV18Survival.binaryCost_append] at hsurvive
  push_cast at hsurvive
  have hbudget : ((K : ℝ) + binaryCost V) * Real.log 2 ≤
      B + α * Real.log (w : ℝ) := by
    have hk : (K : ℝ) ≤ binaryCost F := by exact_mod_cast hKF
    have hl2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    nlinarith
  exact source_budget hα hcost hdepth hsource hbudget

/-- A survival exponent below the sharp source-cost threshold makes every
sufficiently large actual joint shell empty. The survival bound is unproved. -/
theorem eventuallyEmpty_of_logSurvivalBound {α B : ℝ}
    (hα : 1 ≤ α) (hslope : 0 < survivalSlope α)
    (hS : LogSurvivalBound α B) : EventuallyEmpty := by
  let c := survivalSlope α * Real.log 2
  have hc : 0 < c := mul_pos hslope (Real.log_pos (by norm_num))
  obtain ⟨K0, hK0⟩ := exists_nat_gt
    (4 * Real.log 3 * (B + α * Real.log 2) / c)
  refine ⟨K0, fun K hK u hJ => ?_⟩
  have hupper := jointShell_budget hα hS hJ
  have hcut : 4 * Real.log 3 * (B + α * Real.log 2) < (K : ℝ) * c := by
    apply (div_lt_iff₀ hc).mp
    exact hK0.trans_le (by exact_mod_cast hK)
  dsimp [c] at hcut
  nlinarith

/-- A small exact power comparison already certifies the exponent 31/8. -/
theorem survivalSlope_thirtyone_eighths_pos :
    0 < survivalSlope (31 / 8) := by
  have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 19)
    (by norm_num : (2 : ℝ) ^ 19 < 3 ^ 12)
  rw [Real.log_pow, Real.log_pow] at hl
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num at hl
  dsimp [survivalSlope]
  nlinarith

/-- Integer-only form of a uniform survival bound with exponent 31/8.
This is a hypothesis, not a theorem about all restricted paths. -/
def EighthPowerSurvivalBound (C : ℕ) : Prop :=
  ∀ (W : List Letter) (w u : ℕ), 0 < w → Path W w u →
    2 ^ (8 * binaryCost W) ≤ C * w ^ 31

/-- The new integer premise follows from the existing cubic premise, with
only the constant changed. Neither premise is proved here. -/
theorem eighthPower_of_cubic {C : ℕ} (hS : HV18Survival.SurvivalBound C) :
    EighthPowerSurvivalBound (C ^ 8) := by
  intro W w u hw hP
  calc
    2 ^ (8 * binaryCost W) = (2 ^ binaryCost W) ^ 8 := by
      rw [← pow_mul]
      congr 1
      ring
    _ ≤ (C * w ^ 3) ^ 8 := Nat.pow_le_pow_left (hS W w u hw hP) 8
    _ = C ^ 8 * w ^ 24 := by ring
    _ ≤ C ^ 8 * w ^ 31 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hw (by norm_num))

theorem logSurvivalBound_of_eighthPower {C : ℕ}
    (hS : EighthPowerSurvivalBound C) :
    LogSurvivalBound (31 / 8) (Real.log (C : ℝ) / 8) := by
  have hC : 0 < C := by
    have hh := hS [] 1 1 (by omega) (Path.nil 1)
    simp only [binaryCost, mul_zero, pow_zero, one_pow, mul_one] at hh
    omega
  intro W w u hw hP
  have hc : (2 : ℝ) ^ (8 * binaryCost W) ≤ (C : ℝ) * (w : ℝ) ^ 31 := by
    exact_mod_cast hS W w u hw hP
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ (8 * binaryCost W)) hc
  rw [Real.log_mul (by exact_mod_cast (Nat.ne_of_gt hC)) (by positivity),
    Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  change (binaryCost W : ℝ) * Real.log 2 ≤
    Real.log (C : ℝ) / 8 + (31 / 8 : ℝ) * Real.log (w : ℝ)
  nlinarith

/-- The former cubic requirement can be weakened to exponent 31/8. -/
theorem eventuallyEmpty_of_eighthPower {C : ℕ}
    (hS : EighthPowerSurvivalBound C) : EventuallyEmpty :=
  eventuallyEmpty_of_logSurvivalBound (by norm_num)
    survivalSlope_thirtyone_eighths_pos (logSurvivalBound_of_eighthPower hS)

/-- The exact threshold from the source-side cost argument. It is about
3.8869, not a proved bound on the survival of every restricted path. -/
noncomputable def criticalExponent : ℝ :=
  (4 * Real.log 3 + 15 * Real.log 2) /
    (15 * Real.log 2 - 6 * Real.log 3)

private theorem critical_den_pos : 0 < 15 * Real.log 2 - 6 * Real.log 3 := by
  have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 3 ^ 2)
    (by norm_num : (3 : ℝ) ^ 2 < 2 ^ 5)
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  linarith

theorem slope_pos_iff_lt_criticalExponent (α : ℝ) :
    0 < survivalSlope α ↔ α < criticalExponent := by
  rw [criticalExponent, lt_div_iff₀ critical_den_pos]
  dsimp [survivalSlope]
  constructor <;> intro h <;> nlinarith

theorem eventuallyEmpty_of_exponent_lt {α B : ℝ}
    (hα : 1 ≤ α) (hcrit : α < criticalExponent)
    (hS : LogSurvivalBound α B) : EventuallyEmpty :=
  eventuallyEmpty_of_logSurvivalBound hα
    ((slope_pos_iff_lt_criticalExponent α).mpr hcrit) hS

/-- An exponent of four is outside the certified range; the slope condition
must not be dropped from the general consumer. -/
theorem survivalSlope_four_neg : survivalSlope 4 < 0 := by
  have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 3 ^ 5)
    (by norm_num : (3 : ℝ) ^ 5 < 2 ^ 8)
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  dsimp [survivalSlope]
  nlinarith

/-- Consume the established shell-to-trajectory bridge with the sharper
exponent range. The uniform survival premise remains explicit. -/
theorem suffixMin_terminates_of_exponent_lt {α B : ℝ}
    (hα : 1 ≤ α) (hcrit : α < criticalExponent)
    (hS : LogSurvivalBound α B) :
    ∀ u > 0, ∃ k, suffixMinIterate k u = none :=
  HV18Termination.suffixMin_terminates_of_eventuallyEmpty
    (eventuallyEmpty_of_exponent_lt hα hcrit hS)

/-- Concrete integer-only consumer for exponent 31/8, using the existing
restricted-trajectory dynamics rather than a fresh route. -/
theorem suffixMin_terminates_of_eighthPower {C : ℕ}
    (hS : EighthPowerSurvivalBound C) :
    ∀ u > 0, ∃ k, suffixMinIterate k u = none :=
  HV18Termination.suffixMin_terminates_of_eventuallyEmpty
    (eventuallyEmpty_of_eighthPower hS)

#print axioms path_log_growth
#print axioms source_budget
#print axioms jointShell_budget
#print axioms eventuallyEmpty_of_logSurvivalBound
#print axioms eventuallyEmpty_of_eighthPower
#print axioms eighthPower_of_cubic
#print axioms eventuallyEmpty_of_exponent_lt
#print axioms survivalSlope_four_neg
#print axioms suffixMin_terminates_of_exponent_lt
#print axioms suffixMin_terminates_of_eighthPower

end CollatzConjecture.HV18SurvivalThreshold
