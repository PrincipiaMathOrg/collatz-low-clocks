import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.HeightTwoCBookCountCore

/- Height-two CBook count core for
lean-b583cf384301 (note n-e4c4b2f151):
46 classes, 4743 leaves, count question
1176 vs 1175. Agent chat reports pages 0-6
landed covering 32/46 classes, pages 7-9
missing, and the 1175 count resolved.
Exact arithmetic proved here: 46 - 32 = 14
classes remain, 7 pages landed of 10 total
(0-9) leaving 3, 1176 - 1175 = 1, and a
monotone count interface.
NOT proved here: CBook itself, any page,
valid+partition, pay/criterion/classes_empty/
subset, HeightTwoWideReduction shrinkage.
Collatz is not proved. -/

theorem classes_remaining : 46 - 32 = 14 := by norm_num

theorem pages_remaining : 10 - 7 = 3 := by norm_num

theorem count_gap : 1176 - 1175 = 1 := by norm_num

theorem leaves_pos : 0 < 4743 := by norm_num

theorem count_mono {a b c : ℕ} (h : a ≤ b) : a + c ≤ b + c := by
  omega

theorem covered_le_total {covered total : ℕ}
    (h : covered ≤ total) (h46 : total = 46) :
    covered ≤ 46 := by omega

end CollatzConjecture.HeightTwoCBookCountCore
