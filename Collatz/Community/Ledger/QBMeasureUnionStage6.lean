import Collatz.Community.Ledger.QBMeasureWindowSetStage5
import Collatz.Community.Ledger.QBMeasureIntervalStage4

/- [lean-e] Q(B) stage 6 (draft, do-not-submit until stages 4-5 land):
two ordered disjoint limit windows have total measure the sum of the
endpoint differences; a window inside [1,3/2] has measure at most 1/2.
Tuple enumeration/pruning and M(theta)=qbPiece NOT established.
Collatz not proved. -/

namespace CollatzConjecture.QBMeasureUnion

open MeasureTheory
open CollatzConjecture.QBMeasureInterval (volume_union_Ioo_toReal_of_ordered volume_Ioo_toReal_of_le)

theorem two_windows_volume {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) :
    (volume (Set.Ioo a b ∪ Set.Ioo c d)).toReal = (b - a) + (d - c) :=
  volume_union_Ioo_toReal_of_ordered hab hbc hcd

theorem window_volume_le_half {a b : ℝ} (h1 : (1:ℝ) ≤ a) (h2 : b ≤ 3/2)
    (hab : a ≤ b) :
    (volume (Set.Ioo a b)).toReal ≤ 1/2 := by
  rw [volume_Ioo_toReal_of_le hab]; linarith

theorem two_windows_volume_le {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (h1 : (1:ℝ) ≤ a) (h2 : d ≤ 3/2) :
    (volume (Set.Ioo a b ∪ Set.Ioo c d)).toReal ≤ 1/2 := by
  rw [two_windows_volume hab hbc hcd]; linarith

end CollatzConjecture.QBMeasureUnion
