import Collatz.Community.Ledger.PureStrongReceiptsAll6
import Collatz.Community.Ledger.PureStrongReceiptsU
import Collatz.Community.Ledger.PureStrongReceiptsV

/-!
# The landed strong pure receipts, collected (seventh list)

`ts7` extends `PureStrongReceiptsAll6.ts6` by the four values of batches U and V. For each of
the 63 values `all_fresh7` gives a height `h` whose class `index t h 0` lies in the strong
removal of `PureStrongClasses.criterion` and outside both earlier removals. These classes are
pairwise disjoint by `PureStrongDisjoint.disjoint`.
-/

namespace CollatzConjecture.PureStrongReceiptsAll7
open MixedLateSquare PureCurrentCylinder PureStrongClasses

/-- The `t` values of batches U and V. -/
def extra7 : List ℕ := [3200, 3264, 3328, 3392]

def ts7 : List ℕ := PureStrongReceiptsAll6.ts6 ++ extra7

theorem ts7_length : ts7.length = 63 := rfl

theorem ts7_nodup : ts7.Nodup := by decide

theorem extra7_fresh : ∀ t ∈ extra7, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  simp [extra7] at ht
  rcases ht with rfl|rfl|rfl|rfl
  exacts [
    ⟨_, PureStrongReceiptsU.new3200⟩,
    ⟨_, PureStrongReceiptsU.new3264⟩,
    ⟨_, PureStrongReceiptsV.new3328⟩,
    ⟨_, PureStrongReceiptsV.new3392⟩]

theorem all_fresh7 : ∀ t ∈ ts7, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact PureStrongReceiptsAll6.all_fresh6 t h
  · exact extra7_fresh t h

#print axioms all_fresh7

end CollatzConjecture.PureStrongReceiptsAll7
