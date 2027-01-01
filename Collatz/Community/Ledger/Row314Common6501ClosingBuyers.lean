import Collatz.Community.Ledger.Row314CarryOriginalAtlas
import Collatz.Community.Ledger.Row314CommonRawOriginal

namespace CollatzConjecture.Row314Common6501ClosingBuyers
open Row314CarryOriginalAtlas (Entry Chart check)
open Row314RegisteredCarryCharts (UsedEntry)
open Row314CommonRawOriginal (Paid)
open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (rawBuyer modulus)

private def gate0 : Entry :=
  ⟨⟨101280178,30233088⟩, Row314WideSix.book28[0]'(by decide +kernel), ⟨Row314WideSix.book28, .w28, List.getElem_mem (by decide +kernel)⟩⟩
private def caller0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_445[12]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_445, .breplace729_445, List.getElem_mem (by decide +kernel)⟩⟩
private def chart0 : Chart := ⟨gate0, caller0, (29896047813883215,72057594037927936), (23943843958360325,57711166318706688), 661470, 1594323, 70, true⟩
private theorem checked0 : check chart0 = true := by decide +kernel
theorem paid0 (x : Nat) (on : x % 1594323 = 498576) : Paid (sourceIndex x) := by
  apply Row314CommonRawOriginal.transport x 498576 1594323 661470 20494 (by decide +kernel) on
  intro j P inv below
  exact Row314CarryOriginalAtlas.original chart0 checked0 j inv below

private def gate1 : Entry :=
  ⟨⟨111357874,30233088⟩, Row314WideSix.book55[0]'(by decide +kernel), ⟨Row314WideSix.book55, .w55, List.getElem_mem (by decide +kernel)⟩⟩
private def caller1 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_445[12]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_445, .breplace729_445, List.getElem_mem (by decide +kernel)⟩⟩
private def chart1 : Chart := ⟨gate1, caller1, (53915245826525860,72057594037927936), (43180899397929221,57711166318706688), 1192911, 1594323, 70, true⟩
private theorem checked1 : check chart1 = true := by decide +kernel
theorem paid1 (x : Nat) (on : x % 1594323 = 1030017) : Paid (sourceIndex x) := by
  apply Row314CommonRawOriginal.transport x 1030017 1594323 1192911 42339 (by decide +kernel) on
  intro j P inv below
  exact Row314CarryOriginalAtlas.original chart1 checked1 j inv below

theorem original (a : SignedRow) (mem : a ∈ rows) (k : Nat)
    (on : k % modulus = a.first → (a.offset+a.stride*(k/modulus)) % 1594323 = 498576 ∨
      (a.offset+a.stride*(k/modulus)) % 1594323 = 1030017)
    {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer a k)) :
    ThreeLowPairRank.Q P (rawBuyer a k) := by
  apply Row314CommonRawOriginal.original a mem k _ inv below
  intro h
  rcases on h with left | right
  · exact paid0 _ left
  · exact paid1 _ right
#print axioms paid0
#print axioms paid1
#print axioms original
end CollatzConjecture.Row314Common6501ClosingBuyers
