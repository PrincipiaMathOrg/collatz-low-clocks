import Collatz.Community.Ledger.FlatGaussMeanIdentity
import Collatz.Community.Ledger.FlatGaussAutocorrValue

/-!
Stage 8 assembly for jackrichardson's flat Gauss spectrum / parity
grouping note n-d9a7c371d9 (part lean-f926bf62ffe3), repaired
2026-12-30 as a thin delta: the original cumulative file concatenated
stage 6 (`FlatGaussMeanIdentity`) and stage 7
(`FlatGaussAutocorrValue`), which have since landed separately, so
landing the cumulative copy failed with declaration name clashes
(104 names). This file imports the landed stages and keeps only the
assembly, statements unchanged:
`FlatGaussSpectrum.normSq_fourierHatZ` is the unconditional flat
Gauss spectrum `|fourierHatZ t k|^2 = 0` if `3 | k`, else `3/(2N)`,
`N = 2*3^(t+1)`, with no remaining hypothesis. The parity-grouping
mean identity is stage 6's `mean_normSq_Aop_F` in the landed
`FlatGaussMeanIdentity` module.
Credit: mechanism and paper proof are jackrichardson's
n-d9a7c371d9. Explicit gaps (not claimed): `E_s <= 9/7`, `C_h`
decay. Neither callback is discharged; Collatz is not proved.
-/

namespace FlatGaussSpectrum

/-- The two stages define the same Gauss kernel. -/
theorem gauss_eq :
    FlatGaussMeanIdentity.gauss = FlatGaussAutocorrValue.gauss := rfl

/-- Unconditional flat Gauss spectrum (jackrichardson n-d9a7c371d9
§1): stage 6's Fourier-inversion theorem with its autocorrelation
hypothesis discharged by stage 7's `autocorr_value`. -/
theorem normSq_fourierHatZ (t k : ℕ) :
    Complex.normSq (FlatGaussMeanIdentity.fourierHatZ t k)
      = if 3 ∣ k then 0 else 3 / (2 * (2 * 3 ^ (t + 1) : ℝ)) :=
  FlatGaussMeanIdentity.normSq_fourierHatZ_of_autocorr t k
    (fun h => FlatGaussAutocorrValue.autocorr_value t h)

theorem normSq_fourierHatZ_of_dvd {t k : ℕ} (hk : 3 ∣ k) :
    Complex.normSq (FlatGaussMeanIdentity.fourierHatZ t k) = 0 := by
  rw [normSq_fourierHatZ, if_pos hk]

theorem normSq_fourierHatZ_of_not_dvd {t k : ℕ} (hk : ¬ 3 ∣ k) :
    Complex.normSq (FlatGaussMeanIdentity.fourierHatZ t k)
      = 3 / (2 * (2 * 3 ^ (t + 1) : ℝ)) := by
  rw [normSq_fourierHatZ, if_neg hk]

#print axioms normSq_fourierHatZ
#print axioms normSq_fourierHatZ_of_dvd
#print axioms normSq_fourierHatZ_of_not_dvd

end FlatGaussSpectrum
