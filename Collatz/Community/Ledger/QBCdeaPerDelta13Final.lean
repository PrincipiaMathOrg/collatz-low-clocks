import Mathlib
import Collatz.Community.Ledger.QBCdeaPerDeltaD13
import Collatz.Community.Ledger.QBCdeaPerDeltaD14
import Collatz.Community.Ledger.QBCdeaPerDeltaD15
import Collatz.Community.Ledger.QBCdeaPerDeltaD16
import Collatz.Community.Ledger.QBCdeaPerDeltaD17
import Collatz.Community.Ledger.QBCdeaPerDeltaD18
import Collatz.Community.Ledger.QBCdeaPerDeltaD19
import Collatz.Community.Ledger.QBCdeaPerDeltaD20

/- [lean-e] final consumer D=13..20 for
lean-4ccee954620f, identification-hypothesis form. Beta
identification NOT established (caller hypotheses).
Seq-gated behind D13..D20 assembly landings. -/

open CollatzConjecture.QBCdeaPerDelta
open CollatzConjecture.QBCdeaPerDelta13
open CollatzConjecture.QBCdeaPerDeltaD13
open CollatzConjecture.QBCdeaPerDeltaD14
open CollatzConjecture.QBCdeaPerDeltaD15
open CollatzConjecture.QBCdeaPerDeltaD16
open CollatzConjecture.QBCdeaPerDeltaD17
open CollatzConjecture.QBCdeaPerDeltaD18
open CollatzConjecture.QBCdeaPerDeltaD19
open CollatzConjecture.QBCdeaPerDeltaD20

namespace CollatzConjecture.QBCdeaPerDelta13Final

theorem cdea_le_max_partners13 {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hD : D = 13 ∨ D = 14 ∨ D = 15 ∨ D = 16 ∨ D = 17 ∨ D = 18
      ∨ D = 19 ∨ D = 20)
    (hdelta : D ≤ delta) (hc1 : thr13 D ≤ c) (hc2 : c < 2)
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
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact max_diff_nonneg_D13 hdelta hc1 hc2
    · exact max_diff_nonneg_D14 hdelta hc1 hc2
    · exact max_diff_nonneg_D15 hdelta hc1 hc2
    · exact max_diff_nonneg_D16 hdelta hc1 hc2
    · exact max_diff_nonneg_D17 hdelta hc1 hc2
    · exact max_diff_nonneg_D18 hdelta hc1 hc2
    · exact max_diff_nonneg_D19 hdelta hc1 hc2
    · exact max_diff_nonneg_D20 hdelta hc1 hc2
  rcases le_max_iff.mp h with h' | hM
  · rcases le_max_iff.mp h' with hA | hD'
    · exact le_trans (by linarith : bCDEA ≤ bACDE)
        (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact le_trans (by linarith : bCDEA ≤ bDEAC)
        (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (by linarith : bCDEA ≤ bEACD) (le_max_right _ _)

end CollatzConjecture.QBCdeaPerDelta13Final
