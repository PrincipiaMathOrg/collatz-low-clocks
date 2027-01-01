import Collatz.Community.Ledger.PureStrongReceiptsAll2
import Collatz.Community.Ledger.PureStrongReceiptsK
import Collatz.Community.Ledger.PureStrongReceiptsL
import Collatz.Community.Ledger.PureStrongReceiptsM
import Collatz.Community.Ledger.PureStrongReceiptsN

/-!
# The landed strong pure receipts, collected (third list)

`ts3` extends `PureStrongReceiptsAll2.ts2` by the eight values of batches K, L, M, N. For each of
the 47 values `all_fresh3` gives a height `h` whose class `index t h 0` lies in the strong
removal of `PureStrongClasses.criterion` and outside both earlier removals. These classes are
pairwise disjoint by `PureStrongDisjoint.disjoint`.
-/

namespace CollatzConjecture.PureStrongReceiptsAll3
open MixedLateSquare PureCurrentCylinder PureStrongClasses

/-- The `t` values of batches K, L, M, N. -/
def extra3 : List ℕ := [1856, 1920, 1984, 2112, 2176, 2240, 2304, 2368]

def ts3 : List ℕ := PureStrongReceiptsAll2.ts2 ++ extra3

theorem ts3_length : ts3.length = 47 := rfl

theorem ts3_nodup : ts3.Nodup := by decide

theorem extra3_fresh : ∀ t ∈ extra3, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  simp [extra3] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [
    ⟨_, PureStrongReceiptsK.new1856⟩,
    ⟨_, PureStrongReceiptsK.new1920⟩,
    ⟨_, PureStrongReceiptsL.new1984⟩,
    ⟨_, PureStrongReceiptsL.new2112⟩,
    ⟨_, PureStrongReceiptsM.new2176⟩,
    ⟨_, PureStrongReceiptsM.new2240⟩,
    ⟨_, PureStrongReceiptsN.new2304⟩,
    ⟨_, PureStrongReceiptsN.new2368⟩]

theorem all_fresh3 : ∀ t ∈ ts3, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact PureStrongReceiptsAll2.all_fresh2 t h
  · exact extra3_fresh t h

#print axioms all_fresh3

end CollatzConjecture.PureStrongReceiptsAll3
