import Mathlib
import Collatz.Community.Ledger.SplitMu510DeepFinalSmall
import Collatz.Community.Ledger.SplitMu510DeepFinalLarge

/-! [lean-g] BACKUP do-not-submit until DeepFinalSmall and
DeepFinalLarge land. Stage of lean-647421c29819: unified
deep-code per-return bound over all 10 deep codes, identification
discharged. Coverage, return-to-bin, actual score/S/land
identification and Gamma/persistence NOT established;
score-form hypothesis explicit. -/

namespace CollatzConjecture.SplitMu510DeepAllFinal

open CollatzConjecture.SplitMu510PhiTable
open CollatzConjecture.SplitMu510DeepFinalSmall
open CollatzConjecture.SplitMu510DeepFinalLarge

/-- Score threshold per deep code; 0 outside the deep codes. -/
def deepThreshold : ℕ → ℤ
  | 0 => -27
  | 6 => -26
  | 7 => -22
  | 8 => -21
  | 9 => -20
  | 10 => -16
  | 11 => -15
  | 12 => -14
  | 46293 => -31
  | 46294 => -37
  | _ => 0

theorem deep_final (code land A S : ℕ)
    (hcode : code ∈ ({0, 6, 7, 8, 9, 10, 11, 12, 46293, 46294} : Finset ℕ))
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ deepThreshold code) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin code ≤ -9 / 200 := by
  fin_cases hcode
  · exact deep_0_final land A S hA hS (by simpa [deepThreshold] using hscore)
  · exact deep_6_final land A S hA hS (by simpa [deepThreshold] using hscore)
  · exact deep_7_final land A S hA hS (by simpa [deepThreshold] using hscore)
  · exact deep_8_final land A S hA hS (by simpa [deepThreshold] using hscore)
  · exact deep_9_final land A S hA hS (by simpa [deepThreshold] using hscore)
  · exact deep_10_final land A S hA hS (by simpa [deepThreshold] using hscore)
  · exact deep_11_final land A S hA hS (by simpa [deepThreshold] using hscore)
  · exact deep_12_final land A S hA hS (by simpa [deepThreshold] using hscore)
  · exact deep_46293_final land A S hA hS (by simpa [deepThreshold] using hscore)
  · exact deep_46294_final land A S hA hS (by simpa [deepThreshold] using hscore)

end CollatzConjecture.SplitMu510DeepAllFinal
