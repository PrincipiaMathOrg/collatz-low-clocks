import Collatz.Community.Ledger.PureStrongReceiptsAll
import Collatz.Community.Ledger.PureStrongReceiptsI
import Collatz.Community.Ledger.PureStrongReceiptsJ

/-!
# The landed strong pure receipts, collected (second list)

`ts2` extends `PureStrongReceiptsAll.ts` by the eight values of batches I and J. For each of the
39 values `all_fresh2` gives a height `h` whose class `index t h 0` lies in the strong removal
of `PureStrongClasses.criterion` and outside both earlier removals. These classes are pairwise
disjoint by `PureStrongDisjoint.disjoint`.
-/

namespace CollatzConjecture.PureStrongReceiptsAll2
open MixedLateSquare PureCurrentCylinder PureStrongClasses

/-- The `t` values of batches I and J. -/
def extra : List ℕ := [1088, 1216, 1344, 1408, 1472, 1600, 1664, 1728]

def ts2 : List ℕ := PureStrongReceiptsAll.ts ++ extra

theorem ts2_length : ts2.length = 39 := rfl

theorem ts2_nodup : ts2.Nodup := by decide

theorem extra_fresh : ∀ t ∈ extra, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  simp [extra] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [
    ⟨_, PureStrongReceiptsI.new1088⟩,
    ⟨_, PureStrongReceiptsI.new1216⟩,
    ⟨_, PureStrongReceiptsI.new1344⟩,
    ⟨_, PureStrongReceiptsI.new1408⟩,
    ⟨_, PureStrongReceiptsJ.new1472⟩,
    ⟨_, PureStrongReceiptsJ.new1600⟩,
    ⟨_, PureStrongReceiptsJ.new1664⟩,
    ⟨_, PureStrongReceiptsJ.new1728⟩]

theorem all_fresh2 : ∀ t ∈ ts2, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact PureStrongReceiptsAll.all_fresh t h
  · exact extra_fresh t h

#print axioms all_fresh2

end CollatzConjecture.PureStrongReceiptsAll2
