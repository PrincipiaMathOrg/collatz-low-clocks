import Collatz.Community.Ledger.PureStrongReceiptsA
import Collatz.Community.Ledger.PureStrongReceiptsB
import Collatz.Community.Ledger.PureStrongReceiptsC
import Collatz.Community.Ledger.PureStrongReceiptsD
import Collatz.Community.Ledger.PureStrongReceiptsE
import Collatz.Community.Ledger.PureStrongReceiptsF
import Collatz.Community.Ledger.PureStrongReceiptsG
import Collatz.Community.Ledger.PureStrongReceiptsH
import Collatz.Community.Ledger.PureStrongReceipt2048
import Collatz.Community.Ledger.PureStrongReceipt3000

/-!
# The landed strong pure receipts, collected

`ts` lists the 31 values of `t` with a landed current-price receipt from batches A–H and
the single files at 2048, 3000, 4096. For each of them `all_fresh` gives a height `h` whose class
`index t h 0` lies in the strong removal of `PureStrongClasses.criterion` and outside both
earlier removals. By `PureStrongDisjoint.disjoint` these classes are pairwise disjoint.
-/

namespace CollatzConjecture.PureStrongReceiptsAll
open MixedLateSquare PureCurrentCylinder PureStrongClasses

/-- The `t` values with a landed strong receipt. -/
def ts : List ℕ := [256, 300, 320, 352, 384, 416, 448, 480, 512, 544, 576, 608, 640, 672, 704, 736, 768, 800, 832, 864, 896, 928, 960, 992, 1152, 1280, 1536, 1792, 2048, 3000, 4096]

theorem ts_length : ts.length = 31 := rfl

theorem ts_nodup : ts.Nodup := by decide

theorem all_fresh : ∀ t ∈ ts, ∃ h, strong (index t h 0) ∧
    ¬HeightThreeResidualRank.covered (index t h 0) ∧
      ¬PureCurrentResidualRank.covered (index t h 0) := by
  intro t ht
  simp [ts] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [
    ⟨_, PureStrongReceiptsA.new256⟩,
    ⟨_, PureStrongReceiptsA.new300⟩,
    ⟨_, PureStrongReceiptsE.new320⟩,
    ⟨_, PureStrongReceiptsE.new352⟩,
    ⟨_, PureStrongReceiptsA.new384⟩,
    ⟨_, PureStrongReceiptsE.new416⟩,
    ⟨_, PureStrongReceiptsB.new448⟩,
    ⟨_, PureStrongReceiptsE.new480⟩,
    ⟨_, PureStrongReceiptsB.new512⟩,
    ⟨_, PureStrongReceiptsG.new544⟩,
    ⟨_, PureStrongReceiptsF.new576⟩,
    ⟨_, PureStrongReceiptsG.new608⟩,
    ⟨_, PureStrongReceiptsB.new640⟩,
    ⟨_, PureStrongReceiptsG.new672⟩,
    ⟨_, PureStrongReceiptsF.new704⟩,
    ⟨_, PureStrongReceiptsG.new736⟩,
    ⟨_, PureStrongReceiptsC.new768⟩,
    ⟨_, PureStrongReceiptsH.new800⟩,
    ⟨_, PureStrongReceiptsF.new832⟩,
    ⟨_, PureStrongReceiptsH.new864⟩,
    ⟨_, PureStrongReceiptsC.new896⟩,
    ⟨_, PureStrongReceiptsH.new928⟩,
    ⟨_, PureStrongReceiptsF.new960⟩,
    ⟨_, PureStrongReceiptsH.new992⟩,
    ⟨_, PureStrongReceiptsC.new1152⟩,
    ⟨_, PureStrongReceiptsD.new1280⟩,
    ⟨_, PureStrongReceiptsD.new1536⟩,
    ⟨_, PureStrongReceiptsD.new1792⟩,
    ⟨_, PureStrongReceipt2048.new2048⟩,
    ⟨_, PureStrongReceipt3000.new3000⟩,
    ⟨_, PureStrongReceipt4096.new4096⟩]

#print axioms all_fresh

end CollatzConjecture.PureStrongReceiptsAll
