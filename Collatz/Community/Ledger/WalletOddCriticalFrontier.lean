import Collatz.Community.Ledger.WalletRay29CatalogTransfer
import Collatz.Community.Ledger.WalletTernaryNative
import Collatz.Community.Ledger.WalletK24TernaryGate
namespace CollatzConjecture.WalletOddCriticalFrontier
open Row314CommonRank (Below Paid parent)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (rank Source)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open WalletCriticalSeeds (raw)
open WalletCriticalSampleCheck (axis)
open WalletTernaryNative (phase)
open WalletK24TernaryGate (owner donor)
theorem kpaid (z:ℕ) (sh:Shield (owner z)):Paid old (WalletCriticalBookPrices.idx .k24 (4235+19683*z)):=by
  obtain ⟨sz,lo,hi⟩:=WalletK24TernaryGate.verified z
  have rate:old (owner z)=Row314CostedPointed.K*(2^30*owner z):=
    WalletCriticalBookTransfer.price (z:=.k24) (v:=4235+19683*z) (fun _=>sh)
  have small:old (donor z)<old (owner z):=by
    rw [rate];exact (WalletCurrentGateBlocks.ceiling _).trans_lt (Nat.mul_lt_mul_of_pos_left sz (Nat.succ_pos _))
  have np:0<donor z:=by unfold donor WalletLadderWords.C;omega
  have unit:donor z%9=1:=by unfold donor WalletLadderWords.C;omega
  have link:owner z=parent (WalletCriticalBookPrices.idx .k24 (4235+19683*z)):=WalletCriticalBookPrices.index_eq _ _
  rw [link] at small lo hi
  exact Or.inr (Or.inr (Or.inl ⟨_,np,unit,small,⟨_,_,lo⟩,⟨_,_,hi⟩⟩))
def Hit (b:ℕ):Prop:=(∃s t,b=raw s t ∧ phase s t) ∨ (∃z,b=owner z ∧ Shield (owner z)) ∨
    ∃z e,e∈WalletCriticalBookPrices.book z ∧ ∃u,b=axis z (e.r+2^e.d*u) ∧ WalletCriticalBookTransfer.Licensed z (e.r+2^e.d*u)
theorem buy {P:ℕ→Prop} (inv:Inv P) {b:ℕ} (h:Hit b):Below rank P b→Q P b:=by
  apply (Row314CriticalHead.step inv _).mp
  rcases h with ⟨s,t,rfl,h⟩|⟨z,rfl,sh⟩|⟨z,e,he,u,rfl,lic⟩
  · exact WalletTernaryNative.full inv h
  · have eq:owner z=parent (WalletCriticalBookPrices.idx .k24 (4235+19683*z)):=WalletCriticalBookPrices.index_eq _ _
    rw [eq];exact Row314CommonRank.pay inv (kpaid z sh)
  · exact WalletCriticalBookTransfer.full inv he u lic
def Remaining (P:ℕ→Prop):=∀h,(∃j c m,Row314FilteredPairs.Filtered h j c m) →
    (∀t,parent h=Row314Ray29Transfer.B t→¬Row314Ray29Starts.Covered t ∧ ¬Row314Ray29Pivots.Covered t ∧ ¬Ray29SecondTransfer.Hit t ∧ ¬WalletRay29NewResidue.Fresh t ∧ ¬WalletRay29CatalogTransfer.Hit t) →
    ¬Hit (parent h) → Below rank P (parent h)→Q P (parent h)
theorem reduce {P:ℕ→Prop} (inv:Inv P):WalletRay29CatalogTransfer.Remaining P↔Remaining P:=by
  constructor
  · intro old h g prior _;exact old h g prior
  · intro next h g prior
    by_cases cut:Hit (parent h)
    · exact buy inv cut
    · exact next h g prior cut
theorem open_steps_iff:(NoNontrivialCycle ∧ NoDivergentOrbit)↔Remaining ReachesOne:=
  WalletRay29CatalogTransfer.open_steps_iff.trans (reduce OneFamilyChainEndToEnd.reachesOne_shortcut_invariant)
#print axioms kpaid
#print axioms buy
#print axioms open_steps_iff
end CollatzConjecture.WalletOddCriticalFrontier
