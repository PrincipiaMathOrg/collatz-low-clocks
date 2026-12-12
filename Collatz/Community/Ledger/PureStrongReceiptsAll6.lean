import Collatz.Community.Ledger.PureStrongReceiptsAll5
import Collatz.Community.Ledger.PureStrongReceiptsS
import Collatz.Community.Ledger.PureStrongReceiptsT

/-!
# The landed strong pure receipts, collected (sixth list)

`ts6` extends `PureStrongReceiptsAll5.ts5` by the four values of batches S and T. For each of
the 59 values `all_fresh6` gives a height `h` whose class `index t h 0` lies in the strong
removal of `PureStrongClasses.criterion` and outside both earlier removals. These classes are
pairwise disjoint by `PureStrongDisjoint.disjoint`.
-/

namespace CollatzConjecture.PureStrongReceiptsAll6
open MixedLateSquare PureCurrentCylinder PureStrongClasses

/-- The `t` values of batches S and T. -/
def extra6 : List ℕ := [2944, 3008, 3072, 3136]

def ts6 : List ℕ := PureStrongReceiptsAll5.ts5 ++ extra6

theorem ts6_length : ts6.length = 59 := rfl

theorem ts6_nodup : ts6.Nodup := by decide

theorem extra6_fresh : ∀ t ∈ extra6, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  simp [extra6] at ht
  rcases ht with rfl|rfl|rfl|rfl
  exacts [
    ⟨_, PureStrongReceiptsS.new2944⟩,
    ⟨_, PureStrongReceiptsS.new3008⟩,
    ⟨_, PureStrongReceiptsT.new3072⟩,
    ⟨_, PureStrongReceiptsT.new3136⟩]

theorem all_fresh6 : ∀ t ∈ ts6, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact PureStrongReceiptsAll5.all_fresh5 t h
  · exact extra6_fresh t h

#print axioms all_fresh6

end CollatzConjecture.PureStrongReceiptsAll6
