import Collatz.Community.Ledger.QBMeasureWindowRootStage2
import Collatz.Community.Ledger.QBMeasureIntervalStage4

/- [lean-e] Q(B) limit-measure M(theta), stage 5 (draft, do-not-submit
until stages 2 and 4 land): a two-sided limit window cut out by two
forms alpha*z*t + beta*z + gamma < 0 at fixed z > 0 is exactly the
open interval between the two affineInv endpoints, and its Lebesgue
measure is the endpoint difference. Tuple enumeration/pruning and the
identification M(theta) = qbPiece theta are NOT established here.
Collatz not proved. -/

namespace CollatzConjecture.QBMeasureWindowSet

open MeasureTheory
open CollatzConjecture.QBMeasureAffineInv (affineInv)
open CollatzConjecture.QBMeasureWindowRoot (window_mem_iff)
open CollatzConjecture.QBMeasureInterval (volume_Ioo_toReal_of_le)

theorem window_set_eq_Ioo {alphaLo betaLo gammaLo alphaHi betaHi gammaHi
    z : ℝ} (hlo : alphaLo < 0) (hhi : 0 < alphaHi) (hz : 0 < z) :
    {t : ℝ | alphaLo * z * t + betaLo * z + gammaLo < 0
      ∧ alphaHi * z * t + betaHi * z + gammaHi < 0}
      = Set.Ioo (affineInv (-betaLo / alphaLo) (-gammaLo / alphaLo) z)
          (affineInv (-betaHi / alphaHi) (-gammaHi / alphaHi) z) := by
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_Ioo]
  exact window_mem_iff hlo hhi hz

theorem window_set_volume_toReal {alphaLo betaLo gammaLo alphaHi betaHi
    gammaHi z : ℝ} (hlo : alphaLo < 0) (hhi : 0 < alphaHi) (hz : 0 < z)
    (hle : affineInv (-betaLo / alphaLo) (-gammaLo / alphaLo) z
      ≤ affineInv (-betaHi / alphaHi) (-gammaHi / alphaHi) z) :
    (volume {t : ℝ | alphaLo * z * t + betaLo * z + gammaLo < 0
      ∧ alphaHi * z * t + betaHi * z + gammaHi < 0}).toReal
      = affineInv (-betaHi / alphaHi) (-gammaHi / alphaHi) z
        - affineInv (-betaLo / alphaLo) (-gammaLo / alphaLo) z := by
  rw [window_set_eq_Ioo hlo hhi hz, volume_Ioo_toReal_of_le hle]

end CollatzConjecture.QBMeasureWindowSet
