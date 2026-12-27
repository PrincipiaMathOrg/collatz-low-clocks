import Collatz.Community.Ledger.QBMeasureUnionStage6
import Collatz.Community.Ledger.QBMeasurePiecesStage3

/- [lean-e] Q(B) stage 7 (draft, do-not-submit until stages 3+6 land):
qbPiece interval measure bounds restated via stage4/6 interfaces and
monotonicity in the endpoint. M(theta)=qbPiece NOT established. -/

namespace CollatzConjecture.QBMeasureBounds

open MeasureTheory
open CollatzConjecture.QBMeasurePieces (qbPiece qbPiece_bounds)
open CollatzConjecture.QBMeasureInterval (qbPiece_interval_volume)

theorem qbPiece_volume_pos {t : ℝ} (h1 : (1:ℝ) ≤ t) (h2 : t ≤ 3/2) :
    0 < (volume (Set.Ioo 0 (qbPiece t))).toReal := by
  rw [qbPiece_interval_volume h1 h2]
  have hb := qbPiece_bounds h1 h2; linarith [hb.1]

theorem qbPiece_volume_le_half {t : ℝ} (h1 : (1:ℝ) ≤ t) (h2 : t ≤ 3/2) :
    (volume (Set.Ioo 0 (qbPiece t))).toReal ≤ 1/2 := by
  rw [qbPiece_interval_volume h1 h2]
  have hb := qbPiece_bounds h1 h2; linarith [hb.2]

end CollatzConjecture.QBMeasureBounds
