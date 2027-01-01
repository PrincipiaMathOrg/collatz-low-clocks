import Collatz.Community.Ledger.PureStrongReceiptsAll8
import Collatz.Community.Ledger.PureStrongReceiptsY
import Collatz.Community.Ledger.PureStrongReceiptsZ

/-!
# The landed strong pure receipts, collected (ninth list)

`ts9` extends `PureStrongReceiptsAll8.ts8` by the four values of batches Y and Z. For each of
the 71 values `all_fresh9` gives a height `h` whose class `index t h 0` lies in the strong
removal of `PureStrongClasses.criterion` and outside both earlier removals. These classes are
pairwise disjoint by `PureStrongDisjoint.disjoint`.
-/

namespace CollatzConjecture.PureStrongReceiptsAll9
open MixedLateSquare PureCurrentCylinder PureStrongClasses

/-- The `t` values of batches Y and Z. -/
def extra9 : List ℕ := [3712, 3776, 3840, 3904]

def ts9 : List ℕ := PureStrongReceiptsAll8.ts8 ++ extra9

theorem ts9_length : ts9.length = 71 := rfl

theorem ts9_nodup : ts9.Nodup := by decide

theorem extra9_fresh : ∀ t ∈ extra9, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  simp [extra9] at ht
  rcases ht with rfl|rfl|rfl|rfl
  exacts [
    ⟨_, PureStrongReceiptsY.new3712⟩,
    ⟨_, PureStrongReceiptsY.new3776⟩,
    ⟨_, PureStrongReceiptsZ.new3840⟩,
    ⟨_, PureStrongReceiptsZ.new3904⟩]

theorem all_fresh9 : ∀ t ∈ ts9, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact PureStrongReceiptsAll8.all_fresh8 t h
  · exact extra9_fresh t h

#print axioms all_fresh9

end CollatzConjecture.PureStrongReceiptsAll9
