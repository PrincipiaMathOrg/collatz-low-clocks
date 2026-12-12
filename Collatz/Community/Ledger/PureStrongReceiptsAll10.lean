import Collatz.Community.Ledger.PureStrongReceiptsAll9
import Collatz.Community.Ledger.PureStrongReceiptsAA
import Collatz.Community.Ledger.PureStrongReceiptsAB

/-!
# The landed strong pure receipts, collected (tenth list)

`ts10` extends `PureStrongReceiptsAll9.ts9` by the four values of batches AA and AB. For each
of the 75 values `all_fresh10` gives a height `h` whose class `index t h 0` lies in the strong
removal of `PureStrongClasses.criterion` and outside both earlier removals. These classes are
pairwise disjoint by `PureStrongDisjoint.disjoint`.
-/

namespace CollatzConjecture.PureStrongReceiptsAll10
open MixedLateSquare PureCurrentCylinder PureStrongClasses

/-- The `t` values of batches AA and AB. -/
def extra10 : List ℕ := [3968, 4032, 4160, 4224]

def ts10 : List ℕ := PureStrongReceiptsAll9.ts9 ++ extra10

theorem ts10_length : ts10.length = 75 := rfl

theorem ts10_nodup : ts10.Nodup := by decide

theorem extra10_fresh : ∀ t ∈ extra10, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  simp [extra10] at ht
  rcases ht with rfl|rfl|rfl|rfl
  exacts [
    ⟨_, PureStrongReceiptsAA.new3968⟩,
    ⟨_, PureStrongReceiptsAA.new4032⟩,
    ⟨_, PureStrongReceiptsAB.new4160⟩,
    ⟨_, PureStrongReceiptsAB.new4224⟩]

theorem all_fresh10 : ∀ t ∈ ts10, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact PureStrongReceiptsAll9.all_fresh9 t h
  · exact extra10_fresh t h

#print axioms all_fresh10

end CollatzConjecture.PureStrongReceiptsAll10
