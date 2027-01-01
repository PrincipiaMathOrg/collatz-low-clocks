import Collatz.Community.Ledger.IndependentParentStrict
import Collatz.Community.Ledger.IndependentRootGuard
import Collatz.Community.Ledger.SingleBottomStrict
import Collatz.Community.Ledger.MixedLateActualWallet
namespace CollatzConjecture.MixedForwardWall
open Finset Function EvenCoverActualParent TriplingNineStackedThree
open CommonRankMixedCentre (a B)
open IndependentParentEndpoints (horizon)
open MixedNamedEvenHelper (c)
open private mono from Collatz.Community.Ledger.MixedLateActualWallet
set_option maxRecDepth 30000

theorem shape (t : ℕ) : B t=MixedNamedEvenHelper.B (7+11*t) := by
  unfold B MixedNamedEvenHelper.B
  rw [show a t=MixedNamedEvenHelper.a (7+11*t) by unfold a MixedNamedEvenHelper.a;omega]

theorem bounds (t : ℕ) : Bottom (B t) ∧ horizon (B t)≤a t ∧ B t≤32*IndependentParentEndpoints.cap (B t) := by
  obtain ⟨k,form,_,_⟩:=CommonRankMixedCentre.previous_low t
  have log : (B t).log2<a t := (Nat.log2_lt (by omega : B t≠0)).mpr (by
    unfold B;have pos:=Nat.two_pow_pos (a t);omega)
  have lim : horizon (B t)≤a t := max_le (by unfold a;omega) log.le
  obtain ⟨i,hi,_,_,lo,_⟩:=IndependentParentEndpoints.clocks (B t)
  refine ⟨Or.inl (by omega),lim,?_⟩
  exact (CommonRankMixedCentre.stubborn t i (hi.trans lim)).1.trans (Nat.mul_le_mul_left 32 lo)

theorem witness {b : ℕ} (bot : Bottom b) (ok : ExactEvenGateCriterion.accepts b=true) :
    MixedLateActualWallet.witness b (horizon b) := by
  rcases Bool.or_eq_true_iff.mp ok with old|both
  · exact MixedLateActualWallet.includes bot old
  obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
  obtain ⟨i,li,px,lc⟩:=(ExactEvenGateCriterion.arm_iff _ _).mp l
  obtain ⟨j,lj,py,rc⟩:=(ExactEvenGateCriterion.arm_iff _ _).mp r
  refine ⟨⟨i,Nat.lt_succ_of_le li⟩,⟨j,Nat.lt_succ_of_le lj⟩,Or.inr (Or.inr (Or.inr ⟨⟨px,?_⟩,⟨py,?_⟩⟩))⟩
  · intro k h;exact (ExactEvenGatePrice.exact px).mpr lc k.val h
  · intro k h;exact (ExactEvenGatePrice.exact py).mpr rc k.val h

theorem rejected (t : ℕ) (late : 20≤t) : ExactEvenGateCriterion.accepts (B t)=false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have wall:=MixedLateActualWallet.fails t 0 (by unfold MixedLateSquare.grade;omega)
  rw [(MixedLateSquare.origin t).1,(MixedLateSquare.origin t).2,Nat.add_zero] at wall
  exact wall (mono (bounds t).2.1 (witness (bounds t).1 ok))

theorem named (t : ℕ) (late : 20≤t) (large : W (c 0)≤5120*W (B t)) :
    ∃ n,c n∈IndependentRootGuard.guarded ExactEvenGateCriterion.accepts ThirdTypedPurchase.frontier (B t) ∧
      c n∉IndependentRootGuard.guarded ExactEvenGateCriterion.accepts SingleBottomPrice.frontier (B t) := by
  obtain ⟨n,old,new,_,cheap⟩:=SingleBottomStrict.strip (bounds t).1 large
  have rank : W (B t)=81000*B t := by rw [shape,MixedPhysicalMember.price]
  rw [rank,SingleBottomPrice.bottom_price] at cheap
  have size : c n<OneBottomTransport.G (c n/3456) := by unfold OneBottomTransport.G;omega
  have bound:=(bounds t).2.2
  simp only [IndependentRootGuard.guarded,rejected t late,Bool.false_eq_true,ite_false]
  refine ⟨n,mem_filter.mpr ⟨old,by omega⟩,fun m=>new (mem_filter.mp m).1⟩

#print axioms rejected
#print axioms named
end CollatzConjecture.MixedForwardWall
