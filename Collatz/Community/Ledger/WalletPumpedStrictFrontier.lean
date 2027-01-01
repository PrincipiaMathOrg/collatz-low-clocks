import Collatz.Community.Ledger.WalletPumpedEveryPrefix
import Collatz.Community.Ledger.WalletPumpedFresh
import Collatz.Community.Ledger.WalletOddCriticalFrontier
namespace CollatzConjecture.WalletPumpedStrictFrontier
open Row314CommonRank (Below parent)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (rank)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open WalletCriticalSampleCheck (axis)
open WalletCriticalBookPrices (idx index_eq)
open WalletPumpedFresh (row Visible)
open WalletPumpedEveryPrefix (S V J)
open WalletPumpedContacts (clock)
open WalletCappedBlocks (Ticket)
def Guard (x:ℕ):Prop:=∃b R g u,x=axis (row b) R ∧
  Ticket old g (idx (row b) R) (79341+2^17*u) (clock (row b)) (J (row b) g)
theorem pays {P:ℕ→Prop} (inv:Inv P) {x:ℕ} (hit:Guard x):Below rank P x→Q P x:=by
  obtain ⟨b,R,_,_,rfl,t⟩:=hit
  apply (Row314CriticalHead.step inv _).mp
  rw [index_eq];exact Row314CommonRank.pay inv (WalletCappedBlocks.buy t)
theorem was_visible {x:ℕ} (hit:WalletOddCriticalFrontier.Hit x):Visible x:=by
  rcases hit with ⟨b,t,eq,h⟩|⟨t,eq,_⟩|⟨z,e,mem,u,eq,_⟩
  · exact Or.inl ⟨b,t,by cases b <;> exact eq,h⟩
  · exact Or.inr (Or.inl ⟨_,eq⟩)
  · exact Or.inr (Or.inr ⟨z,e,by cases z <;> exact mem,u,eq⟩)
theorem strict (b:Bool) (g:ℕ):∃v u:ℕ,∀t:ℕ,
    let z:=row b
    let R:=256*(v+S g*t)
    ¬WalletOddCriticalFrontier.Hit (axis z R) ∧ Guard (axis z R) ∧
      Ticket old g (idx z R) (79341+2^17*(u+V z g*256*t)) (clock z) (J z g):=by
  obtain ⟨v,u,h⟩:=WalletPumpedEveryPrefix.prefix_at b g 8 0
  refine ⟨v,u,fun t=>?_⟩
  dsimp only
  obtain ⟨pos,pay⟩:=h t
  simp only [Nat.zero_add] at pos pay
  have ex:=WalletPumpedFresh.omitted (b:=b) pos (Nat.mul_mod_right 256 _)
  exact ⟨fun was=>ex (was_visible was),⟨_,_,_,_,rfl,pay⟩,pay⟩
def Remaining (P:ℕ→Prop):=∀h,(∃j c m,Row314FilteredPairs.Filtered h j c m) →
    (∀t,parent h=Row314Ray29Transfer.B t→¬Row314Ray29Starts.Covered t ∧ ¬Row314Ray29Pivots.Covered t ∧ ¬Ray29SecondTransfer.Hit t ∧ ¬WalletRay29NewResidue.Fresh t ∧ ¬WalletRay29CatalogTransfer.Hit t) →
    ¬(WalletOddCriticalFrontier.Hit (parent h) ∨ Guard (parent h))→Below rank P (parent h)→Q P (parent h)
theorem reduce {P:ℕ→Prop} (inv:Inv P):WalletOddCriticalFrontier.Remaining P↔Remaining P:=by
  constructor
  · intro prior h filt prev nohit
    exact prior h filt prev (fun x=>nohit (Or.inl x))
  · intro next h filt prev oldhit
    by_cases buy:Guard (parent h)
    · exact pays inv buy
    · exact next h filt prev (fun x=>x.elim oldhit buy)
theorem open_steps_iff:(NoNontrivialCycle ∧ NoDivergentOrbit)↔Remaining ReachesOne:=
  WalletOddCriticalFrontier.open_steps_iff.trans (reduce OneFamilyChainEndToEnd.reachesOne_shortcut_invariant)
#print axioms strict
#print axioms open_steps_iff
end CollatzConjecture.WalletPumpedStrictFrontier
