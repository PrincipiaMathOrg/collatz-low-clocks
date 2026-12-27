import Mathlib
import Collatz.Community.Ledger.QBCdeaPerDeltaD8

/- [lean-e] Final consumer of lean-8416eebc1ba8: per-delta
thresholds D=3..8, identification-hypothesis form. The three
diff identifications with beta partner values are caller
hypotheses; beta identification itself NOT established.
Do-not-submit until QBCdeaPerDeltaD8 lands. -/

open CollatzConjecture.QBCdeaPerDelta
open CollatzConjecture.QBCdeaPerDeltaD3
open CollatzConjecture.QBCdeaPerDeltaD4
open CollatzConjecture.QBCdeaPerDeltaD5
open CollatzConjecture.QBCdeaPerDeltaD6
open CollatzConjecture.QBCdeaPerDeltaD7
open CollatzConjecture.QBCdeaPerDeltaD8

namespace CollatzConjecture.QBCdeaPerDeltaFinal

theorem cdea_le_max_partners {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hD : D = 3 ∨ D = 4 ∨ D = 5 ∨ D = 6 ∨ D = 7 ∨ D = 8)
    (hdelta : D ≤ delta) (hc1 : thr D ≤ c) (hc2 : c < 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : bEACD = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bEACD := by
  have h : 0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) a) := by
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl
    · exact max_diff_nonneg_D3 hdelta hc1 hc2
    · exact max_diff_nonneg_D4 hdelta hc1 hc2
    · exact max_diff_nonneg_D5 hdelta hc1 hc2
    · exact max_diff_nonneg_D6 hdelta hc1 hc2
    · exact max_diff_nonneg_D7 hdelta hc1 hc2
    · exact max_diff_nonneg_D8 hdelta hc1 hc2
  rcases le_max_iff.mp h with h' | hM
  · rcases le_max_iff.mp h' with hA | hD'
    · exact le_trans (by linarith : bCDEA ≤ bACDE)
        (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact le_trans (by linarith : bCDEA ≤ bDEAC)
        (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (by linarith : bCDEA ≤ bEACD) (le_max_right _ _)

end CollatzConjecture.QBCdeaPerDeltaFinal
