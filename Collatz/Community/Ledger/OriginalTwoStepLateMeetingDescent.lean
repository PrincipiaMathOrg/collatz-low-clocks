import Collatz.Community.Ledger.OriginalPrimitiveTwoAddresses
import Collatz.Community.Ledger.OriginalRemainingPairDescent
import Collatz.Community.Ledger.WidePaidSeparation

/-! # Two cheaper comparisons while every ordinary search through its bit horizon misses

All three labels belong to the original fourth residual and avoid the seven
translated starting families. The lower trajectories share one affordable
value, and the upper trajectories join in the reverse order.
-/
namespace CollatzConjecture.OriginalTwoStepLateMeetingDescent

open Function OriginalPrimitiveTwoContacts
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (upper)
open OriginalRemainingPairDescent (Remaining)
open OriginalPrimitiveTwoMeetingBarrier (Separated)
open OneFamilyChainEndToEnd (V)
open private remaining_of_outside from Collatz.Community.Ledger.OriginalRemainingPairDescent
local notation "T" => shortcutStep
set_option Elab.async false

private theorem estimate : WidePaidDiophantine.CZRational23 :=
  WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23

/-- Each original meeting would require a clock beyond that parent's
own bit length. The two comparisons to cheaper pairs already hold. -/
theorem cofinal (L : ℕ) : ∃ v, L<D v ∧ D v<C v ∧ C v<B v ∧
    Remaining (B v) ∧ Remaining (C v) ∧ Remaining (D v) ∧
    V (D v)<V (C v) ∧ V (C v)<V (B v) ∧
    T^[45] (B v)=common v ∧ T^[56] (C v)=common v ∧ T^[67] (D v)=common v ∧
    0<common v ∧ 196609*common v<D v ∧
    T^[11] (upper (D v))=upper (C v) ∧ T^[11] (upper (C v))=upper (B v) ∧
    (Meet (B v) (upper (B v)) ↔ Meet (D v) (upper (D v))) ∧
    Separated (B v) ∧ Separated (C v) ∧ Separated (D v) := by
  obtain ⟨v,large,h⟩:=OriginalPrimitiveTwoAddresses.cofinal estimate L
  obtain ⟨rb,rc,rd⟩:=h.residual
  obtain ⟨lb,lc,ld⟩:=clocks v
  obtain ⟨pos,paid⟩:=smallest_wallet v
  exact ⟨v,large,h.second.smaller,h.first.smaller,
    remaining_of_outside rb (fun j w=>(OriginalPrimitiveThreeOutside.outside v j w).1),
    remaining_of_outside rc (fun j w=>(OriginalPrimitiveThreeOutside.outside v j w).2.1),
    remaining_of_outside rd (fun j w=>(OriginalPrimitiveThreeOutside.outside v j w).2.2),
    h.second.rank,h.first.rank,lb,lc,ld,pos,paid,h.second.upper_return,h.first.upper_return,
    (h.first.coupled.trans h.second.coupled).meeting,h.squares⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000 in
/-- At the numerical base of the progression all six trajectories
in fact visit 20. The two columns of clocks each have spacing eleven. -/
theorem anchor_visits : T^[108] (B 0)=20 ∧ T^[119] (C 0)=20 ∧ T^[130] (D 0)=20 ∧
    T^[260] (upper (B 0))=20 ∧ T^[271] (upper (C 0))=20 ∧ T^[282] (upper (D 0))=20 := by
  decide +kernel

#print axioms cofinal
#print axioms anchor_visits
end CollatzConjecture.OriginalTwoStepLateMeetingDescent
