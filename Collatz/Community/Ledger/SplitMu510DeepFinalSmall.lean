import Mathlib
import Collatz.Community.Ledger.SplitMu510DeepCorollaries
import Collatz.Community.Ledger.SplitMu510PhiIdentSmall

/-! [lean-g] Stage of lean-647421c29819: small deep-code
per-return bounds with identification discharged (PhiIdentSmall).
Coverage, return-to-bin, actual score/S/land identification and
Gamma/persistence NOT established; score-form hypothesis explicit. -/

namespace CollatzConjecture.SplitMu510DeepFinalSmall

open CollatzConjecture.SplitMu510PhiTable
open CollatzConjecture.SplitMu510DeepCorollaries
open CollatzConjecture.SplitMu510PhiIdentSmall

theorem deep_0_final (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-27 : ℤ)) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 0 ≤ -9 / 200 :=
  deep_0_per_return land A S hA hS hscore phiBin_0

theorem deep_6_final (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-26 : ℤ)) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 6 ≤ -9 / 200 :=
  deep_6_per_return land A S hA hS hscore phiBin_6

theorem deep_7_final (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-22 : ℤ)) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 7 ≤ -9 / 200 :=
  deep_7_per_return land A S hA hS hscore phiBin_7

theorem deep_8_final (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-21 : ℤ)) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 8 ≤ -9 / 200 :=
  deep_8_per_return land A S hA hS hscore phiBin_8

theorem deep_9_final (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-20 : ℤ)) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 9 ≤ -9 / 200 :=
  deep_9_per_return land A S hA hS hscore phiBin_9

theorem deep_10_final (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-16 : ℤ)) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 10 ≤ -9 / 200 :=
  deep_10_per_return land A S hA hS hscore phiBin_10

theorem deep_11_final (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-15 : ℤ)) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 11 ≤ -9 / 200 :=
  deep_11_per_return land A S hA hS hscore phiBin_11

theorem deep_12_final (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-14 : ℤ)) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 12 ≤ -9 / 200 :=
  deep_12_per_return land A S hA hS hscore phiBin_12

end CollatzConjecture.SplitMu510DeepFinalSmall
