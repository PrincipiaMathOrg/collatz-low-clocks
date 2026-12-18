import Collatz.Community.Ledger.PureBelowQuarterResidual

namespace CollatzConjecture.PureBelowQuarterShallow
open TriplingNineStackedThree PureBelowQuarterCatalogue
open private physical from Collatz.Community.Ledger.PureBelowQuarterCatalogue

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def cell : Fin 20 → Entry := ![
  ⟨3879708, 4782969, 5320558324, 5509980288, 1166432347, 1207959552, 23, 3, 24, 4, true, 1⟩,
  ⟨2167287, 14348907, 10082269684, 16529940864, 1473565339, 2415919104, 24, 3, 25, 4, true, 1⟩,
  ⟨9439062, 14348907, 12654601588, 16529940864, 1849522267, 2415919104, 24, 3, 25, 4, true, 1⟩,
  ⟨2478327, 43046721, 44855919604, 49589822592, 8741170459, 9663676416, 26, 3, 27, 4, true, 1⟩,
  ⟨3389820, 43046721, 41466734452, 49589822592, 8080712587, 9663676416, 26, 3, 27, 4, true, 1⟩,
  ⟨3402942, 43046721, 21754761076, 49589822592, 4239397531, 9663676416, 26, 3, 27, 4, true, 1⟩,
  ⟨6941508, 43046721, 12203624692, 49589822592, 2378146843, 9663676416, 26, 3, 27, 4, true, 1⟩,
  ⟨9294720, 43046721, 47656959220, 49589822592, 9287015131, 9663676416, 26, 3, 27, 4, true, 1⟩,
  ⟨18619813, 43046721, 10525620340, 49589822592, 2051150491, 9663676416, 23, 0, 27, 4, true, 1⟩,
  ⟨19010456, 43046721, 41170429684, 49589822592, 8022971035, 9663676416, 26, 3, 27, 4, true, 1⟩,
  ⟨21917166, 43046721, 9710296948, 49589822592, 1892266651, 9663676416, 26, 3, 27, 4, true, 1⟩,
  ⟨24186573, 43046721, 27659610100, 49589822592, 5390088283, 9663676416, 26, 3, 27, 4, true, 1⟩,
  ⟨26987550, 43046721, 49491099892, 49589822592, 9644438107, 9663676416, 26, 3, 27, 4, true, 1⟩,
  ⟨29132084, 43046721, 32042591092, 49589822592, 6244209307, 9663676416, 23, 0, 23, 0, true, 1⟩,
  ⟨32295399, 43046721, 10369484020, 49589822592, 2020723867, 9663676416, 26, 3, 27, 4, true, 1⟩,
  ⟨40549137, 43046721, 8993878516, 49589822592, 1752656635, 9663676416, 26, 3, 27, 4, true, 1⟩,
  ⟨41141814, 43046721, 11286554356, 49589822592, 2199435355, 9663676416, 26, 3, 27, 4, true, 1⟩,
  ⟨41870923, 43046721, 92861554420, 99179645184, 18096132763, 19327352832, 23, 0, 31, 8, true, 1⟩,
  ⟨42742698, 43046721, 36327109492, 49589822592, 3539571355, 4831838208, 25, 3, 26, 4, true, 1⟩,
  ⟨42911097, 43046721, 31305897460, 49589822592, 6100648219, 9663676416, 26, 3, 27, 4, true, 1⟩
]

theorem checked : ∀ i : Fin 20, Valid (cell i) := by decide +kernel

def source (i : Fin 20) (v : ℕ) : ℕ :=
  2^(812+66*((cell i).first+(cell i).period*v))-12

theorem covered (i : Fin 20) (v : ℕ) :
    PureBelowQuarterResidual.covered (source i v) :=
  ⟨cell i, checked i, v, rfl⟩

theorem bothRanks (i : Fin 20) (v : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (source i v) →
      (P (source i v) ↔ P (9*source i v-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (source i v) →
      (P (source i v) ↔ P (9*source i v-1))) :=
  purchase (checked i) inv v (source i v) rfl

def tenth : Fin 20 := ⟨18, by decide⟩

theorem belowTenth (v : ℕ) :
    ∃ q, source tenth v = parent (cell tenth) q ∧
      0 < donor (cell tenth) q ∧ 10 * donor (cell tenth) q < source tenth v := by
  have ok := checked tenth
  obtain ⟨small, initial, jump, _⟩ := ok
  obtain ⟨q, eq⟩ := physical small initial jump v
  change source tenth v = parent (cell tenth) q at eq
  refine ⟨q, eq, ?_, ?_⟩
  · change 0 < 3539571355+4831838208*q
    omega
  · rw [eq]
    change 10*(3539571355+4831838208*q) < 36327109492+49589822592*q
    omega

#print axioms checked
#print axioms covered
#print axioms bothRanks
#print axioms belowTenth
end CollatzConjecture.PureBelowQuarterShallow
