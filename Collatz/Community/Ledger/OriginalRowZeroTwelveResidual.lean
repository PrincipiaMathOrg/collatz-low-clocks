import Collatz.Community.Ledger.OriginalRowZeroTwelvePaired

/-! # Fourth-residual witnesses for the literal two-arm row-zero descent

The upper source floor handles the forward test. The finite exact-word
bank and the sound pruned inverse search decide the remaining tests at
both endpoints of each witness.
-/
namespace CollatzConjecture.OriginalRowZeroTwelveResidual

open Function
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalRowZeroTwelveReturn (B C)
open OriginalRowZeroTwelvePaired (Reduction short paid)
open TriplingFullHorizonResidual (Residual4)
open TriplingOneFamilySparseRequests (drops)
open OriginalParentReturnWords (Meet)
open private UpperMiss residual from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
local notation "T" => shortcutStep
set_option Elab.async false

private theorem checked {u : ℕ} (small : Meet (B u) (C u))
    (live : drops (rowSource (B u)) ((rowSource (B u)).log2+1) (rowSource (B u))=false)
    (mb : UpperMiss (B u)) (mc : UpperMiss (C u)) :
    Reduction u ∧ Residual4 (B u) ∧ Residual4 (C u) := by
  have pos : 0<rowSource (B u) := by rw [(OriginalRowZeroTwelveReturn.sources u).1];omega
  have step:=OriginalRowZeroTwelveReturn.of_live ((FullHorizonOccupancy.live_iff_drops pos).mpr live)
  obtain ⟨_,less,_,low,pb,pc⟩:=OriginalRowZeroTwelveReturn.bounds u
  exact ⟨⟨step,small⟩,residual (low.trans less.le) pb step.parent_live mb,
    residual low pc step.child_live mc⟩

private theorem short_miss : UpperMiss 155795008474 ∧ UpperMiss 145893085210 := by
  unfold UpperMiss;decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem paid_parent_miss : UpperMiss 3741686058199007382490 := by
  unfold UpperMiss;decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem paid_child_miss : UpperMiss 3503874278551242395674 := by
  unfold UpperMiss;decide +kernel

/-- Both endpoints of the short straight return are in the published
fourth residual and have genuine live row-zero sources. -/
theorem short_anchor :
    Reduction (short 0) ∧ Residual4 155795008474 ∧ Residual4 145893085210 := by
  obtain ⟨left,right⟩:=OriginalRowZeroTwelvePaired.short_clock 0
  exact checked (u:=short 0) ⟨22,33,left.trans right.symm⟩ (by decide +kernel) short_miss.1 short_miss.2

/-- Both endpoints of the seventeen-lap return are in the published
fourth residual despite their shared affordable lower ordinary value. -/
theorem paid_anchor :
    Reduction (paid 0) ∧ Residual4 3741686058199007382490 ∧ Residual4 3503874278551242395674 := by
  obtain ⟨left,right⟩:=OriginalRowZeroTwelvePaired.paid_clock 0
  exact checked (u:=paid 0) ⟨56,67,left.trans right.symm⟩ (by decide +kernel) paid_parent_miss paid_child_miss

#print axioms short_anchor
#print axioms paid_anchor
end CollatzConjecture.OriginalRowZeroTwelveResidual
