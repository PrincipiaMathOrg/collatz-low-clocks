import Collatz.Community.Ledger.PureStrongReceiptsAll4
import Collatz.Community.Ledger.PureStrongReceiptsQ
import Collatz.Community.Ledger.PureStrongReceiptsR

/-!
# The landed strong pure receipts, collected (fifth list)

`ts5` extends `PureStrongReceiptsAll4.ts4` by the four values of batches Q and R. For each of
the 55 values `all_fresh5` gives a height `h` whose class `index t h 0` lies in the strong
removal of `PureStrongClasses.criterion` and outside both earlier removals. These classes are
pairwise disjoint by `PureStrongDisjoint.disjoint`.
-/

namespace CollatzConjecture.PureStrongReceiptsAll5
open MixedLateSquare PureCurrentCylinder PureStrongClasses

/-- The `t` values of batches Q and R. -/
def extra5 : List ℕ := [2688, 2752, 2816, 2880]

def ts5 : List ℕ := PureStrongReceiptsAll4.ts4 ++ extra5

theorem ts5_length : ts5.length = 55 := rfl

theorem ts5_nodup : ts5.Nodup := by decide

theorem extra5_fresh : ∀ t ∈ extra5, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  simp [extra5] at ht
  rcases ht with rfl|rfl|rfl|rfl
  exacts [
    ⟨_, PureStrongReceiptsQ.new2688⟩,
    ⟨_, PureStrongReceiptsQ.new2752⟩,
    ⟨_, PureStrongReceiptsR.new2816⟩,
    ⟨_, PureStrongReceiptsR.new2880⟩]

theorem all_fresh5 : ∀ t ∈ ts5, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact PureStrongReceiptsAll4.all_fresh4 t h
  · exact extra5_fresh t h

#print axioms all_fresh5

end CollatzConjecture.PureStrongReceiptsAll5
