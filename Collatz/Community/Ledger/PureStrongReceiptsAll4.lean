import Collatz.Community.Ledger.PureStrongReceiptsAll3
import Collatz.Community.Ledger.PureStrongReceiptsO
import Collatz.Community.Ledger.PureStrongReceiptsP

/-!
# The landed strong pure receipts, collected (fourth list)

`ts4` extends `PureStrongReceiptsAll3.ts3` by the four values of batches O and P. For each of
the 51 values `all_fresh4` gives a height `h` whose class `index t h 0` lies in the strong
removal of `PureStrongClasses.criterion` and outside both earlier removals. These classes are
pairwise disjoint by `PureStrongDisjoint.disjoint`.
-/

namespace CollatzConjecture.PureStrongReceiptsAll4
open MixedLateSquare PureCurrentCylinder PureStrongClasses

/-- The `t` values of batches O and P. -/
def extra4 : List ℕ := [2432, 2496, 2560, 2624]

def ts4 : List ℕ := PureStrongReceiptsAll3.ts3 ++ extra4

theorem ts4_length : ts4.length = 51 := rfl

theorem ts4_nodup : ts4.Nodup := by decide

theorem extra4_fresh : ∀ t ∈ extra4, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  simp [extra4] at ht
  rcases ht with rfl|rfl|rfl|rfl
  exacts [
    ⟨_, PureStrongReceiptsO.new2432⟩,
    ⟨_, PureStrongReceiptsO.new2496⟩,
    ⟨_, PureStrongReceiptsP.new2560⟩,
    ⟨_, PureStrongReceiptsP.new2624⟩]

theorem all_fresh4 : ∀ t ∈ ts4, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact PureStrongReceiptsAll3.all_fresh3 t h
  · exact extra4_fresh t h

#print axioms all_fresh4

end CollatzConjecture.PureStrongReceiptsAll4
