import Mathlib

/-!
# Classification-metric finite algebra (thinking-f)

Abstract finite algebra for Cohen's kappa, F1, MCC, balanced accuracy,
G-mean squared, likelihood ratios, Youden's J, markedness, and F-beta.
All statements are exact rational identities at explicitly named inputs;
no census, persistence, or route instantiation is claimed.  The point is
accounting discipline: several of these metrics move under prevalence
shifts or beta changes while sensitivity/specificity stay fixed, so they
must not be read as route facts without their inputs.

Connection to Collatz: prevents kappa/MCC/F1/BA/LR/F-beta misreadings
from being read as uniform-gamma / StepOnS route facts toward
`noDivergentOrbit` / `noNontrivialCycle`.  Persistence, instantiation,
both Row314 callbacks and ChartAsk remain open.  Collatz is not proved
or claimed close.
-/

namespace ClassificationMetricAlgebra

/-- Cohen's kappa from observed and expected agreement. -/
noncomputable def kappa (po pe : ℝ) : ℝ := (po - pe) / (1 - pe)

/-- F1 score from true/false positives and false negatives.
Note there is no `tn` argument: F1 is TN-free by definition. -/
noncomputable def f1 (tp fp fn : ℝ) : ℝ := 2 * tp / (2 * tp + fp + fn)

/-- Matthews correlation coefficient. -/
noncomputable def mcc (tp fp fn tn : ℝ) : ℝ :=
  (tp * tn - fp * fn) /
    Real.sqrt ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))

/-- Balanced accuracy from sensitivity and specificity. -/
noncomputable def balancedAccuracy (sens spec : ℝ) : ℝ := (sens + spec) / 2

/-- Accuracy at prevalence `prev` with given sensitivity/specificity. -/
noncomputable def accuracy (prev sens spec : ℝ) : ℝ :=
  prev * sens + (1 - prev) * spec

/-- Positive likelihood ratio. -/
noncomputable def lrPlus (sens spec : ℝ) : ℝ := sens / (1 - spec)

/-- Negative likelihood ratio. -/
noncomputable def lrMinus (sens spec : ℝ) : ℝ := (1 - sens) / spec

/-- Youden's J statistic. -/
noncomputable def youdenJ (sens spec : ℝ) : ℝ := sens + spec - 1

/-- Markedness: PPV + NPV - 1. -/
noncomputable def markedness (tp fp fn tn : ℝ) : ℝ :=
  tp / (tp + fp) + tn / (tn + fn) - 1

/-- F-beta score, parametrized by `betaSq = β^2` to stay rational:
`(1+β²)·tp / ((1+β²)·tp + β²·fn + fp)`. -/
noncomputable def fBeta (betaSq tp fp fn : ℝ) : ℝ :=
  (1 + betaSq) * tp / ((1 + betaSq) * tp + betaSq * fn + fp)

/-! ## (1) Kappa: same observed agreement, different expected agreement -/

theorem kappa_pe_half : kappa (9 / 10) (1 / 2) = 4 / 5 := by
  norm_num [kappa]

theorem kappa_pe_82 : kappa (9 / 10) (82 / 100) = 4 / 9 := by
  norm_num [kappa]

/-- Kappa is not determined by observed agreement alone. -/
theorem kappa_depends_on_pe : kappa (9 / 10) (1 / 2) ≠ kappa (9 / 10) (82 / 100) := by
  rw [kappa_pe_half, kappa_pe_82]; norm_num

/-! ## (2) F1 is TN-free; MCC is not -/

theorem f1_nine_one_one : f1 9 1 1 = 9 / 10 := by
  norm_num [f1]

theorem mcc_tn9 : mcc 9 1 1 9 = 4 / 5 := by
  have h : Real.sqrt ((9 + 1 : ℝ) * (9 + 1) * (9 + 1) * (9 + 1)) = 100 := by
    rw [show (9 + 1 : ℝ) * (9 + 1) * (9 + 1) * (9 + 1) = 100 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  norm_num [mcc, h]

theorem mcc_tn999 : mcc 9 1 1 999 = 899 / 1000 := by
  have h : Real.sqrt ((9 + 1 : ℝ) * (9 + 1) * (999 + 1) * (999 + 1)) = 10000 := by
    rw [show (9 + 1 : ℝ) * (9 + 1) * (999 + 1) * (999 + 1) = 10000 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  norm_num [mcc, h]

theorem mcc_sq_tn999 : (mcc 9 1 1 999) ^ 2 = 808201 / 1000000 := by
  rw [mcc_tn999]; norm_num

/-- Same TP/FP/FN (hence same F1), different TN: MCC moves. -/
theorem mcc_depends_on_tn : mcc 9 1 1 9 ≠ mcc 9 1 1 999 := by
  rw [mcc_tn9, mcc_tn999]; norm_num

/-! ## (3) Balanced accuracy vs accuracy -/

theorem ba_sens1_spec_half : balancedAccuracy 1 (1 / 2) = 3 / 4 := by
  norm_num [balancedAccuracy]

/-- Accuracy at prevalence 9/10 with sens 1, spec 1/2. -/
theorem acc_prev_high : accuracy (9 / 10) 1 (1 / 2) = 19 / 20 := by
  norm_num [accuracy]

/-- Accuracy at prevalence 1/10 with the same sens 1, spec 1/2:
accuracy collapses while balanced accuracy is unchanged. -/
theorem acc_prev_low : accuracy (1 / 10) 1 (1 / 2) = 11 / 20 := by
  norm_num [accuracy]

theorem ba_sens1_spec_quarter : balancedAccuracy 1 (1 / 4) = 5 / 8 := by
  norm_num [balancedAccuracy]

/-- G-mean squared at sens 1, spec 1/4. -/
theorem gmean_sq : (1 : ℝ) * (1 / 4) = 1 / 4 := by norm_num

theorem ba_sens0_spec1 : balancedAccuracy 0 1 = 1 / 2 := by
  norm_num [balancedAccuracy]

/-! ## (4) Likelihood ratios, DOR, Youden J, markedness at sens = spec = 9/10 -/

theorem lr_plus : lrPlus (9 / 10) (9 / 10) = 9 := by
  norm_num [lrPlus]

theorem lr_minus : lrMinus (9 / 10) (9 / 10) = 1 / 9 := by
  norm_num [lrMinus]

/-- Diagnostic odds ratio LR+ / LR- = 81. -/
theorem dor : lrPlus (9 / 10) (9 / 10) / lrMinus (9 / 10) (9 / 10) = 81 := by
  rw [lr_plus, lr_minus]; norm_num

theorem youden : youdenJ (9 / 10) (9 / 10) = 4 / 5 := by
  norm_num [youdenJ]

/-- Markedness at balanced counts TP9 FP1 FN1 TN9 (sens = spec = 9/10). -/
theorem markedness_balanced : markedness 9 1 1 9 = 4 / 5 := by
  norm_num [markedness]

/-- Markedness at prevalence-shifted counts TP9 FP99 FN1 TN891, which have
the same sensitivity and specificity 9/10: markedness drops to 55/669
while Youden's J (a function of sens/spec only) stays 4/5. -/
theorem markedness_prevalence_shift : markedness 9 99 1 891 = 55 / 669 := by
  norm_num [markedness]

theorem markedness_moves_youden_fixed :
    markedness 9 1 1 9 ≠ markedness 9 99 1 891 ∧ youdenJ (9 / 10) (9 / 10) = 4 / 5 := by
  refine ⟨?_, youden⟩
  rw [markedness_balanced, markedness_prevalence_shift]; norm_num

/-! ## (5) F-beta ranking reversal: A = TP5 FP0 FN5 vs B = TP9 FP5 FN1 -/

theorem fhalf_a : fBeta (1 / 4) 5 0 5 = 5 / 6 := by
  norm_num [fBeta]

theorem fhalf_b : fBeta (1 / 4) 9 5 1 = 15 / 22 := by
  norm_num [fBeta]

theorem ftwo_a : fBeta 4 5 0 5 = 5 / 9 := by
  norm_num [fBeta]

theorem ftwo_b : fBeta 4 9 5 1 = 5 / 6 := by
  norm_num [fBeta]

/-- A beats B at β = 1/2 but loses at β = 2: F-beta rankings are
beta-relative, not absolute. -/
theorem fbeta_ranking_reversal :
    fBeta (1 / 4) 5 0 5 > fBeta (1 / 4) 9 5 1 ∧
    fBeta 4 5 0 5 < fBeta 4 9 5 1 := by
  rw [fhalf_a, fhalf_b, ftwo_a, ftwo_b]
  constructor <;> norm_num

end ClassificationMetricAlgebra

#print axioms ClassificationMetricAlgebra.kappa_pe_half
#print axioms ClassificationMetricAlgebra.mcc_sq_tn999
#print axioms ClassificationMetricAlgebra.markedness_moves_youden_fixed
#print axioms ClassificationMetricAlgebra.fbeta_ranking_reversal
