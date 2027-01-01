import Mathlib

/-!
# Finite score algebra guards

Exact rational examples showing that ranking, reference-relative skill,
Spiegelhalter sign, precision, and Youden's index do not by themselves
certify calibration level, prevalence-transported precision, or
decision-optimal thresholds.  Abstract finite algebra only; no persistence,
census, gamma, or StepOnS claim is made.
-/

namespace FiniteScoreAlgebra

/-- Brier score of two positive and two negative scored cases. -/
def brier22 (p₁ p₂ n₁ n₂ : ℚ) : ℚ :=
  ((1 - p₁) ^ 2 + (1 - p₂) ^ 2 + n₁ ^ 2 + n₂ ^ 2) / 4

/-- Tjur discrimination slope for two positives and two negatives. -/
def tjur22 (p₁ p₂ n₁ n₂ : ℚ) : ℚ :=
  (p₁ + p₂) / 2 - (n₁ + n₂) / 2

/-- Brier skill score against a reference Brier score. -/
def bss (bs bsRef : ℚ) : ℚ := 1 - bs / bsRef

/-- One Spiegelhalter-type expected term. -/
def spiegelhalterTerm (p q : ℚ) : ℚ := (q - p) * (1 - 2 * p)

/-- Precision at sensitivity, specificity, and prevalence. -/
def precision (sens spec pi : ℚ) : ℚ :=
  (sens * pi) / (sens * pi + (1 - spec) * (1 - pi))

/-- Negative predictive value at sensitivity, specificity, and prevalence. -/
def npv (sens spec pi : ℚ) : ℚ :=
  (spec * (1 - pi)) / (spec * (1 - pi) + (1 - sens) * pi)

/-- Youden's J statistic. -/
def youdenJ (sens spec : ℚ) : ℚ := sens + spec - 1

/-- Error rate at sensitivity, specificity, and prevalence. -/
def errorRate (sens spec pi : ℚ) : ℚ :=
  pi * (1 - sens) + (1 - pi) * (1 - spec)

/-- Every positive outranks every negative in the AUC example, so all
four positive-negative pairs are correctly ordered. -/
theorem auc_example_all_pairs :
    (49 / 100 : ℚ) < 51 / 100 ∧ (48 / 100 : ℚ) < 51 / 100 ∧
    (49 / 100 : ℚ) < 52 / 100 ∧ (48 / 100 : ℚ) < 52 / 100 := by
  norm_num

theorem brier_example :
    brier22 (51 / 100) (52 / 100) (49 / 100) (48 / 100) = 941 / 4000 := by
  norm_num [brier22]

theorem tjur_example :
    tjur22 (51 / 100) (52 / 100) (49 / 100) (48 / 100) = 3 / 100 := by
  norm_num [tjur22]

/-- The strictly monotone remap also has every positive above every
negative, but its Brier score is `1 / 4000`. -/
theorem remap_all_pairs_and_brier :
    ((2 / 100 : ℚ) < 99 / 100 ∧ (1 / 100 : ℚ) < 99 / 100 ∧
      (2 / 100 : ℚ) < 98 / 100 ∧ (1 / 100 : ℚ) < 98 / 100) ∧
    brier22 (99 / 100) (98 / 100) (2 / 100) (1 / 100) = 1 / 4000 := by
  norm_num [brier22]

theorem bss_climatology_reference :
    bss (81 / 100) (1 / 4) = -56 / 25 := by
  norm_num [bss]

theorem bss_weak_reference :
    bss (81 / 100) (9 / 10) = 1 / 10 := by
  norm_num [bss]

theorem spiegelhalter_overforecast :
    spiegelhalterTerm (9 / 10) (1 / 2) = 8 / 25 := by
  norm_num [spiegelhalterTerm]

theorem spiegelhalter_underforecast :
    spiegelhalterTerm (1 / 10) (1 / 2) = 8 / 25 := by
  norm_num [spiegelhalterTerm]

theorem spiegelhalter_half_vanishes (q : ℚ) :
    spiegelhalterTerm (1 / 2) q = 0 := by
  norm_num [spiegelhalterTerm]

theorem precision_balanced :
    precision (9 / 10) (9 / 10) (1 / 2) = 9 / 10 := by
  norm_num [precision]

theorem precision_rare :
    precision (9 / 10) (9 / 10) (1 / 100) = 1 / 12 := by
  norm_num [precision]

theorem npv_rare :
    npv (9 / 10) (9 / 10) (1 / 100) = 891 / 892 := by
  norm_num [npv]

theorem youden_A :
    youdenJ 1 (1 / 2) = 1 / 2 ∧ errorRate 1 (1 / 2) (9 / 10) = 1 / 20 := by
  norm_num [youdenJ, errorRate]

theorem youden_B :
    youdenJ (3 / 5) 1 = 3 / 5 ∧ errorRate (3 / 5) 1 (9 / 10) = 9 / 25 := by
  norm_num [youdenJ, errorRate]

/-- Youden's index prefers B although B has the larger error rate at
prevalence `9 / 10`. -/
theorem youden_prefers_higher_error :
    youdenJ 1 (1 / 2) < youdenJ (3 / 5) 1 ∧
    errorRate 1 (1 / 2) (9 / 10) < errorRate (3 / 5) 1 (9 / 10) := by
  norm_num [youdenJ, errorRate]

end FiniteScoreAlgebra
