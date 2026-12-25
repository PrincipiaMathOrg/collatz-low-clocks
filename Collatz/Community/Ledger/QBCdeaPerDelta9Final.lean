import Mathlib
import Collatz.Community.Ledger.QBCdeaPerDeltaD9
import Collatz.Community.Ledger.QBCdeaPerDeltaD10
import Collatz.Community.Ledger.QBCdeaPerDeltaD11
import Collatz.Community.Ledger.QBCdeaPerDeltaD12

/- [lean-e] PREP do-not-submit: final consumer D=9..12 gap chain,
identification-hypothesis form. Beta identification NOT established
(caller hypotheses). Seq-gated behind D9..D12 assembly landings. -/

open CollatzConjecture.QBCdeaPerDelta
open CollatzConjecture.QBCdeaPerDelta9
open CollatzConjecture.QBCdeaPerDeltaD9
open CollatzConjecture.QBCdeaPerDeltaD10
open CollatzConjecture.QBCdeaPerDeltaD11
open CollatzConjecture.QBCdeaPerDeltaD12

namespace CollatzConjecture.QBCdeaPerDelta9Final

theorem cdea_le_max_partners9 {D delta a d s : ℕ} {c : ℝ}
    {bCDEA bACDE bDEAC bEACD : ℝ}
    (hD : D = 9 ∨ D = 10 ∨ D = 11 ∨ D = 12)
    (hdelta : D ≤ delta) (hc1 : thr9 D ≤ c) (hc2 : c < 2)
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
    rcases hD with rfl | rfl | rfl | rfl
    · exact max_diff_nonneg_D9 hdelta hc1 hc2
    · exact max_diff_nonneg_D10 hdelta hc1 hc2
    · exact max_diff_nonneg_D11 hdelta hc1 hc2
    · exact max_diff_nonneg_D12 hdelta hc1 hc2
  rcases le_max_iff.mp h with h' | hM
  · rcases le_max_iff.mp h' with hA | hD'
    · exact le_trans (by linarith : bCDEA ≤ bACDE)
        (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact le_trans (by linarith : bCDEA ≤ bDEAC)
        (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (by linarith : bCDEA ≤ bEACD) (le_max_right _ _)

end CollatzConjecture.QBCdeaPerDelta9Final
