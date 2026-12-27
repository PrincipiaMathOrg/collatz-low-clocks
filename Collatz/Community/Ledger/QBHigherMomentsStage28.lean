import Mathlib

/-! [lean-i] lean-deee864d6161 stage28 BACKUP do-not-submit:
kurtosis / harmonic-mean conditional assembly. Given raw moments
E1..E4 (stages 25-27 supply E1/E2 integral identification,
stages 22-24 supply E3/E4 and inverse), variance and fourth
central moment are the exact polynomials below and kurtosis is
their ratio; harmonic mean is the reciprocal of E[1/M].
Numeric kurtosis 1.5931918 is NOT proved here: sensitivity
d(kurt)/dE4 ~ 9.2e8, so E1..E4 must each be known to ~1e-12
for 1e-3 kurtosis accuracy; the 1e-6 log-prime intervals of
stages 17/26 are far too wide. Consumer must supply tight
E1..E4 boxes; this file only fixes the exact assembly.
Q(B) moments/Gamma are NOT established by this file alone. -/

namespace CollatzConjecture.QBHigherMomentsStage28

theorem variance_eq (E1 E2 : ℝ) :
    E2 - 2 * E1 * E1 + E1 ^ 2 = E2 - E1 ^ 2 := by ring

theorem central4_eq (E1 E2 E3 E4 : ℝ) :
    E4 - 4 * E1 * E3 + 6 * E1 ^ 2 * E2 - 4 * E1 ^ 3 * E1 + E1 ^ 4
      = E4 - 4 * E1 * E3 + 6 * E1 ^ 2 * E2 - 3 * E1 ^ 4 := by ring

theorem kurtosis_eq (E1 E2 E3 E4 : ℝ) :
    (E4 - 4 * E1 * E3 + 6 * E1 ^ 2 * E2 - 3 * E1 ^ 4)
        / (E2 - E1 ^ 2) ^ 2
      = (E4 - 4 * E1 * E3 + 6 * E1 ^ 2 * E2 - 4 * E1 ^ 3 * E1
          + E1 ^ 4)
        / (E2 - 2 * E1 * E1 + E1 ^ 2) ^ 2 := by
  rw [central4_eq, variance_eq]

theorem harmonic_mean_eq {invE hm : ℝ} (h : invE ≠ 0)
    (hhm : hm = invE⁻¹) : hm * invE = 1 := by
  rw [hhm, inv_mul_cancel₀ h]

theorem kurtosis_pos_of {E1 E2 E3 E4 : ℝ}
    (hvar : 0 < E2 - E1 ^ 2)
    (hc4 : 0 < E4 - 4 * E1 * E3 + 6 * E1 ^ 2 * E2 - 3 * E1 ^ 4) :
    0 < (E4 - 4 * E1 * E3 + 6 * E1 ^ 2 * E2 - 3 * E1 ^ 4)
      / (E2 - E1 ^ 2) ^ 2 :=
  div_pos hc4 (pow_pos hvar 2)

end CollatzConjecture.QBHigherMomentsStage28
