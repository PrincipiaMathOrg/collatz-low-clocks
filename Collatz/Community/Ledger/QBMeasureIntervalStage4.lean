import Collatz.Community.Ledger.QBMeasurePiecesStage3

/- [lean-e] Q(B) limit-measure M(theta), stage 4 (draft, do-not-submit
until stage 3 lands): interval-length bridge. The Lebesgue measure of
an open interval is its length, ordered disjoint intervals add, and
qbPiece t is the length of (0, qbPiece t) on [1, 3/2]. That M(theta)
equals qbPiece (tuple enumeration/pruning and the limit-window union
identification) is NOT established here. Collatz not proved. -/

namespace CollatzConjecture.QBMeasureInterval

open MeasureTheory Set
open CollatzConjecture.QBMeasurePieces (qbPiece qbPiece_bounds)

theorem volume_Ioo_toReal_of_le {a b : ℝ} (h : a ≤ b) :
    (volume (Set.Ioo a b)).toReal = b - a := by
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

theorem volume_union_Ioo_toReal_of_ordered {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (volume (Set.Ioo a b ∪ Set.Ioo c d)).toReal = (b - a) + (d - c) := by
  have hdisj : Disjoint (Set.Ioo a b) (Set.Ioo c d) := by
    rw [Set.disjoint_left]
    rintro x ⟨-, hxb⟩ ⟨hcx, -⟩
    linarith
  rw [measure_union hdisj measurableSet_Ioo, Real.volume_Ioo,
    Real.volume_Ioo,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

theorem qbPiece_interval_volume {t : ℝ} (h1 : (1 : ℝ) ≤ t)
    (h2 : t ≤ 3 / 2) :
    (volume (Set.Ioo 0 (qbPiece t))).toReal = qbPiece t := by
  have hb := qbPiece_bounds h1 h2
  have hpos : (0 : ℝ) ≤ qbPiece t := by linarith [hb.1]
  rw [volume_Ioo_toReal_of_le hpos, sub_zero]

theorem qbPiece_interval_volume_bounds {t : ℝ} (h1 : (1 : ℝ) ≤ t)
    (h2 : t ≤ 3 / 2) :
    (245 / 1296 : ℝ) ≤ (volume (Set.Ioo 0 (qbPiece t))).toReal
      ∧ (volume (Set.Ioo 0 (qbPiece t))).toReal ≤ 7229 / 34992 := by
  rw [qbPiece_interval_volume h1 h2]
  exact qbPiece_bounds h1 h2

end CollatzConjecture.QBMeasureInterval
