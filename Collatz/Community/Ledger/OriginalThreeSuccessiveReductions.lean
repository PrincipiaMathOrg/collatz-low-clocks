import Collatz.Community.Ledger.OriginalMixedReducedInduction
import Collatz.Community.Ledger.OriginalPrimitiveThirdCenter
import Collatz.Community.Ledger.WidePaidSeparation
import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-! # Four original pairs and three strictly decreasing reductions

The first two reductions use the same source word. The last uses a
different word and reaches the original upper arm at clock 41. The four
lower trajectories have a single affordable meeting.
-/
namespace CollatzConjecture.OriginalThreeSuccessiveReductions

open Function Filter OriginalPrimitiveTwoContacts
open OriginalPrimitiveFourResidual (center Physical Joint)
open OriginalPrimitiveTwoMeetingBarrier (Separated)
open OriginalRemainingPairDescent (Remaining)
open OriginalRemainingPairAlternative (Total Complete)
open OriginalSinglePairReduction (upper)
open OriginalParentReturnWords (Meet)
open OriginalCenteredReturnFamily (members)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open WidePaidEnumeration (count)
local notation "T" => shortcutStep
set_option Elab.async false

private theorem estimate : WidePaidDiophantine.CZRational23 :=
  WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23

/-- All four labels lie in the literal fourth residual outside the seven
initial translated families. An ordinary self-meeting at any label must
use a clock beyond that label's own binary length. -/
theorem cofinal (L : ℕ) : ∃ b c d e w : ℕ,
    L<e ∧ e<d ∧ d<c ∧ c<b ∧ V e<V d ∧ V d<V c ∧ V c<V b ∧
    (∀ x∈[b,c,d,e], S x ∧ Remaining x ∧ Separated x) ∧
    T^[45] b=w ∧ T^[56] c=w ∧ T^[67] d=w ∧ T^[86] e=w ∧ 0<w ∧ 196609*w<e ∧
    T^[11] (upper c)=upper b ∧ T^[22] (upper d)=upper b ∧ T^[41] (upper e)=upper b ∧
    (Meet b (upper b) ↔ Meet e (upper e)) := by
  obtain ⟨v,e,large,h⟩:=OriginalPrimitiveFourResidual.cofinal estimate
    OriginalPrimitiveThirdCenter.transient OriginalPrimitiveThirdCenter.seed_free L
  obtain ⟨rb,rc,rd,re⟩:=h.remaining
  obtain ⟨sb,sc,sd,se⟩:=h.squares
  obtain ⟨lb,lc,ld⟩:=clocks v
  obtain ⟨_,le,wp,fee⟩:=h.third.wallet
  have ud : T^[22] (upper (D v))=upper (B v) := by
    rw [show 22=11+11 by decide,iterate_add_apply,h.second.upper_return,h.first.upper_return]
  refine ⟨B v,C v,D v,e,common v,large,h.third.smaller,h.second.smaller,h.first.smaller,
    h.third.rank,h.second.rank,h.first.rank,?_,lb,lc,ld,le,wp,fee,h.first.upper_return,ud,
    OriginalPrimitiveThirdContact.upper41 h.third.balance,((h.first.coupled.trans h.second.coupled).trans h.third.coupled).meeting⟩
  intro x mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact ⟨h.first.parent_sparse,rb,sb⟩
  · exact ⟨h.first.child_sparse,rc,sc⟩
  · exact ⟨h.second.child_sparse,rd,sd⟩
  · exact ⟨h.third.child_sparse,re,se⟩

theorem share : Tendsto (fun m=>((members center Physical Joint m).card:ℝ)/count m) atTop (nhds 1) :=
  OriginalPrimitiveFourResidual.share estimate OriginalPrimitiveThirdCenter.transient OriginalPrimitiveThirdCenter.seed_free

/-- On the remaining set after removing every proved chart and the first
three positions of each chain, universality is exactly the open conjecture. -/
theorem induction_iff : Total ↔ Complete OriginalMixedReducedInduction.Remaining :=
  OriginalMixedReducedInduction.one_child_iff TriplingFullHorizonResidual.r4_iff_collatz

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1200000 in
/-- At the verified finite example, all eight trajectories visit 26. -/
theorem sample_visits : let v:=27943503; let e:=36614063321977448903833902394
    T^[341] (B v)=26 ∧ T^[352] (C v)=26 ∧ T^[363] (D v)=26 ∧ T^[382] e=26 ∧
    T^[596] (upper (B v))=26 ∧ T^[607] (upper (C v))=26 ∧
    T^[618] (upper (D v))=26 ∧ T^[637] (upper e)=26 := by decide +kernel

#print axioms cofinal
#print axioms share
#print axioms induction_iff
#print axioms sample_visits
end CollatzConjecture.OriginalThreeSuccessiveReductions
