import Mathlib
import Collatz.Community.Ledger.SplitMu510DeepAssembly
import Collatz.Community.Ledger.SplitMu510DeepCodes

/-! [lean-g]
Stage of lean-647421c29819: per-code deep corollaries.
Each combines landed deep_<code> with deep_per_return under an
explicit identification hypothesis phiBin code = phi[code]/10000.
Identification, coverage, return-to-bin, actual score/S/land and
Gamma/persistence NOT established. -/

namespace CollatzConjecture.SplitMu510DeepCorollaries

open CollatzConjecture.SplitMu510PhiTable
open CollatzConjecture.SplitMu510DeepAssembly
open CollatzConjecture.SplitMu510DeepCodes

theorem deep_0_per_return (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-27 : ℤ))
    (hid : phiBin 0 = ((-89250 : ℤ) : ℚ) / 10000) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 0 ≤ -9 / 200 :=
  deep_per_return 0 land A S (-89250) hid (deep_0 A hA S (by simp only [Finset.mem_Icc] at hS ⊢; omega) hscore)

theorem deep_6_per_return (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-26 : ℤ))
    (hid : phiBin 6 = ((-58850 : ℤ) : ℚ) / 10000) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 6 ≤ -9 / 200 :=
  deep_per_return 6 land A S (-58850) hid (deep_6 A hA S (by simp only [Finset.mem_Icc] at hS ⊢; omega) hscore)

theorem deep_7_per_return (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-22 : ℤ))
    (hid : phiBin 7 = ((-28450 : ℤ) : ℚ) / 10000) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 7 ≤ -9 / 200 :=
  deep_per_return 7 land A S (-28450) hid (deep_7 A hA S (by simp only [Finset.mem_Icc] at hS ⊢; omega) hscore)

theorem deep_8_per_return (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-21 : ℤ))
    (hid : phiBin 8 = ((-28450 : ℤ) : ℚ) / 10000) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 8 ≤ -9 / 200 :=
  deep_per_return 8 land A S (-28450) hid (deep_8 A hA S (by simp only [Finset.mem_Icc] at hS ⊢; omega) hscore)

theorem deep_9_per_return (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-20 : ℤ))
    (hid : phiBin 9 = ((-3950 : ℤ) : ℚ) / 10000) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 9 ≤ -9 / 200 :=
  deep_per_return 9 land A S (-3950) hid (deep_9 A hA S (by simp only [Finset.mem_Icc] at hS ⊢; omega) hscore)

theorem deep_10_per_return (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-16 : ℤ))
    (hid : phiBin 10 = ((26450 : ℤ) : ℚ) / 10000) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 10 ≤ -9 / 200 :=
  deep_per_return 10 land A S (26450) hid (deep_10 A hA S (by simp only [Finset.mem_Icc] at hS ⊢; omega) hscore)

theorem deep_11_per_return (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-15 : ℤ))
    (hid : phiBin 11 = ((26450 : ℤ) : ℚ) / 10000) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 11 ≤ -9 / 200 :=
  deep_per_return 11 land A S (26450) hid (deep_11 A hA S (by simp only [Finset.mem_Icc] at hS ⊢; omega) hscore)

theorem deep_12_per_return (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-14 : ℤ))
    (hid : phiBin 12 = ((50950 : ℤ) : ℚ) / 10000) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 12 ≤ -9 / 200 :=
  deep_per_return 12 land A S (50950) hid (deep_12 A hA S (by simp only [Finset.mem_Icc] at hS ⊢; omega) hscore)

theorem deep_46293_per_return (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-31 : ℤ))
    (hid : phiBin 46293 = ((-113750 : ℤ) : ℚ) / 10000) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 46293 ≤ -9 / 200 :=
  deep_per_return 46293 land A S (-113750) hid (deep_46293 A hA S (by simp only [Finset.mem_Icc] at hS ⊢; omega) hscore)

theorem deep_46294_per_return (land A S : ℕ)
    (hA : A ∈ Finset.range 26) (hS : S ∈ Finset.Icc 8 25)
    (hscore : 25 * (A : ℤ) - 6 * (S : ℤ) ≤ (-37 : ℤ))
    (hid : phiBin 46294 = ((-168650 : ℤ) : ℚ) / 10000) :
    (25 * (A : ℚ) - 6 * (S : ℚ)) + (51 / 100) * (S : ℚ)
      + phiBin land - phiBin 46294 ≤ -9 / 200 :=
  deep_per_return 46294 land A S (-168650) hid (deep_46294 A hA S (by simp only [Finset.mem_Icc] at hS ⊢; omega) hscore)

end CollatzConjecture.SplitMu510DeepCorollaries
