import Collatz.Community.Ledger.PureStrongReceiptsAll10
import Collatz.Community.Ledger.PureStrongReceiptsAC
import Collatz.Community.Ledger.PureStrongReceiptsAD
import Collatz.Community.Ledger.PureStrongReceiptsAE
import Collatz.Community.Ledger.PureStrongReceiptsAF

/-!
# The landed strong pure receipts, collected (eleventh list)

`ts11` extends `PureStrongReceiptsAll10.ts10` by the four single-value files AC–AF. For each of
the 79 values `all_fresh11` gives a height `h` whose class `index t h 0` lies in the strong
removal of `PureStrongClasses.criterion` and outside both earlier removals. These classes are
pairwise disjoint by `PureStrongDisjoint.disjoint`.
-/

namespace CollatzConjecture.PureStrongReceiptsAll11
open MixedLateSquare PureCurrentCylinder PureStrongClasses

/-- The `t` values of files AC, AD, AE, AF. -/
def extra11 : List ℕ := [4288, 4352, 4416, 4480]

def ts11 : List ℕ := PureStrongReceiptsAll10.ts10 ++ extra11

theorem ts11_length : ts11.length = 79 := rfl

theorem ts11_nodup : ts11.Nodup := by decide

theorem extra11_fresh : ∀ t ∈ extra11, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  simp [extra11] at ht
  rcases ht with rfl|rfl|rfl|rfl
  exacts [
    ⟨_, PureStrongReceiptsAC.new4288⟩,
    ⟨_, PureStrongReceiptsAD.new4352⟩,
    ⟨_, PureStrongReceiptsAE.new4416⟩,
    ⟨_, PureStrongReceiptsAF.new4480⟩]

theorem all_fresh11 : ∀ t ∈ ts11, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact PureStrongReceiptsAll10.all_fresh10 t h
  · exact extra11_fresh t h

#print axioms all_fresh11

end CollatzConjecture.PureStrongReceiptsAll11
