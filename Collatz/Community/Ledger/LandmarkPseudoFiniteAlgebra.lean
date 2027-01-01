import Mathlib

/-!
# Landmark / pseudo-obs / IPCW-Brier / CITL-slope / AUCt / AJ finite algebra

Abstract exact rational examples (thinking-f). No census, no persistence,
no Collatz instantiation is asserted.
-/

namespace LandmarkPseudoFiniteAlgebra

theorem landmark_ratios :
    (1 / 16 : ℚ) / (1 / 2) = 1 / 8 ∧
    (1 / 16 : ℚ) / (1 / 4) = 1 / 4 ∧
    (1 / 4 : ℚ) / (1 / 2) = 1 / 2 ∧
    (1 / 2 : ℚ) * (1 / 4) = 1 / 8 := by
  norm_num

theorem pseudo_examples :
    (5 / 6 : ℚ) + 1 / 2 + 1 / 6 = 3 / 2 ∧
    ((5 / 6 : ℚ) + 1 / 2 + 1 / 6) / 3 = 1 / 2 ∧
    (2 / 9 : ℚ) / 6 = 1 / 27 ∧
    (1 : ℚ) < 3 / 2 := by
  norm_num

theorem ipcw_examples :
    (5 / 4 : ℚ) * (1 / 4) = 5 / 16 ∧
    2 * (1 / 4 : ℚ) = 1 / 2 ∧
    10 * (1 / 4 : ℚ) = 5 / 2 ∧
    (1 : ℚ) < 10 * (1 / 4) ∧
    (1 / 2 : ℚ) / (4 / 5) = 5 / 8 ∧
    (5 / 8 : ℚ) * (1 / 4) = 5 / 32 := by
  norm_num

theorem brier_examples :
    (1 / 2 : ℚ) * (9 / 16) + (1 / 2) * (1 / 16) = 5 / 16 ∧
    (5 / 16 : ℚ) - 1 / 4 = 1 / 16 ∧
    ((1 / 4 : ℚ) + 3 / 4) / 2 = 1 / 2 := by
  norm_num

theorem auc_examples :
    (3 / 4 : ℚ) = 3 / 4 ∧
    (1 + 1 / 2 + 1 + 1 : ℚ) / 4 = 7 / 8 := by
  norm_num

theorem aj_examples :
    (1 / 4 : ℚ) + (1 / 2) * (1 / 4) = 3 / 8 ∧
    1 - (3 / 4 : ℚ) * (3 / 4) = 7 / 16 ∧
    (7 / 16 : ℚ) - 3 / 8 = 1 / 16 ∧
    (3 / 8 : ℚ) + 1 / 4 + 3 / 8 = 1 := by
  norm_num

end LandmarkPseudoFiniteAlgebra
