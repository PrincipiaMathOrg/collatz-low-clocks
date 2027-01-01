import Collatz.Community.Ledger.PureStrongReceiptsAll7
import Collatz.Community.Ledger.PureStrongReceiptsW
import Collatz.Community.Ledger.PureStrongReceiptsX

/-!
# The landed strong pure receipts, collected (eighth list)

`ts8` extends `PureStrongReceiptsAll7.ts7` by the four values of batches W and X. For each of
the 67 values `all_fresh8` gives a height `h` whose class `index t h 0` lies in the strong
removal of `PureStrongClasses.criterion` and outside both earlier removals. These classes are
pairwise disjoint by `PureStrongDisjoint.disjoint`.
-/

namespace CollatzConjecture.PureStrongReceiptsAll8
open MixedLateSquare PureCurrentCylinder PureStrongClasses

/-- The `t` values of batches W and X. -/
def extra8 : List ℕ := [3456, 3520, 3584, 3648]

def ts8 : List ℕ := PureStrongReceiptsAll7.ts7 ++ extra8

theorem ts8_length : ts8.length = 67 := rfl

theorem ts8_nodup : ts8.Nodup := by decide

theorem extra8_fresh : ∀ t ∈ extra8, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  simp [extra8] at ht
  rcases ht with rfl|rfl|rfl|rfl
  exacts [
    ⟨_, PureStrongReceiptsW.new3456⟩,
    ⟨_, PureStrongReceiptsW.new3520⟩,
    ⟨_, PureStrongReceiptsX.new3584⟩,
    ⟨_, PureStrongReceiptsX.new3648⟩]

theorem all_fresh8 : ∀ t ∈ ts8, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact PureStrongReceiptsAll7.all_fresh7 t h
  · exact extra8_fresh t h

#print axioms all_fresh8

end CollatzConjecture.PureStrongReceiptsAll8
