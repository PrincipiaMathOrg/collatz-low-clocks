import Mathlib
import Collatz.Community.Ledger.SplitMu510DeepCorollaries
import Collatz.Community.Ledger.SplitMu510PhiIdentLarge

/-! [lean-g] BACKUP do-not-submit until PhiIdentLarge lands.
Stage of lean-647421c29819: large deep-code per-return bounds
with identification discharged. Coverage, return-to-bin, actual
score/S/land identification and Gamma/persistence NOT
established; score-form hypothesis explicit. -/

namespace CollatzConjecture.SplitMu510DeepFinalLarge

open CollatzConjecture.SplitMu510PhiTable
open CollatzConjecture.SplitMu510DeepCorollaries
open CollatzConjecture.SplitMu510PhiIdentLarge

theorem deep_46293_final (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-31 : ℤ)) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 46293 ≤ -9 / 200 :=
  deep_46293_per_return land A S hA hS hscore phiBin_46293

theorem deep_46294_final (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-37 : ℤ)) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 46294 ≤ -9 / 200 :=
  deep_46294_per_return land A S hA hS hscore phiBin_46294

end CollatzConjecture.SplitMu510DeepFinalLarge
