import Collatz.Community.Ledger.WalletNestedOriginal
import Collatz.Community.Ledger.WalletNestedFresh
import Collatz.Community.Ledger.WalletPumpedStrictFrontier
namespace CollatzConjecture.WalletNestedRank
open WalletNestedSeed (Ball)
open WalletNestedOriginal (depth)
open WalletPumpedFresh (row)
open WalletCriticalSampleCheck (axis)
open WalletCriticalBookPrices (idx index_eq)
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (rank)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
def Guard (x:ℕ):Prop:=∃b R, x=axis (row b) R ∧ Ball (row b) (depth 0) R
theorem pays {P:ℕ→Prop} (inv:Inv P) {x:ℕ} (hit:Guard x):Below rank P x→Q P x:=by
  obtain ⟨b,R,rfl,h⟩:=hit
  have neq:row b≠.k24:=by cases b <;> decide
  obtain ⟨t,ticket⟩:=WalletNestedOriginal.ticket _ h (fun k=>(neq k).elim)
  apply (Row314CriticalHead.step inv _).mp
  rw [index_eq]
  exact Row314CommonRank.pay inv (WalletCappedBlocks.buy ticket)
def Remaining (P:ℕ→Prop):=∀h,(∃j c m,Row314FilteredPairs.Filtered h j c m) →
    (∀t,parent h=Row314Ray29Transfer.B t→¬Row314Ray29Starts.Covered t ∧ ¬Row314Ray29Pivots.Covered t ∧ ¬Ray29SecondTransfer.Hit t ∧ ¬WalletRay29NewResidue.Fresh t ∧ ¬WalletRay29CatalogTransfer.Hit t) →
    ¬(WalletOddCriticalFrontier.Hit (parent h) ∨ WalletPumpedStrictFrontier.Guard (parent h) ∨ Guard (parent h))→Below rank P (parent h)→Q P (parent h)
theorem reduce {P:ℕ→Prop} (inv:Inv P):WalletPumpedStrictFrontier.Remaining P↔Remaining P:=by
  constructor
  · intro prior h filt prev nohit
    exact prior h filt prev (fun a=>a.elim (fun x=>nohit (Or.inl x)) (fun x=>nohit (Or.inr (Or.inl x))))
  · intro next h filt prev old
    by_cases buy:Guard (parent h)
    · exact pays inv buy
    · exact next h filt prev (fun a=>a.elim (fun x=>old (Or.inl x)) (fun x=>x.elim (fun y=>old (Or.inr y)) buy))
theorem open_steps_iff:(NoNontrivialCycle ∧ NoDivergentOrbit)↔Remaining ReachesOne:=
  WalletPumpedStrictFrontier.open_steps_iff.trans (reduce OneFamilyChainEndToEnd.reachesOne_shortcut_invariant)
#print axioms open_steps_iff
end CollatzConjecture.WalletNestedRank
