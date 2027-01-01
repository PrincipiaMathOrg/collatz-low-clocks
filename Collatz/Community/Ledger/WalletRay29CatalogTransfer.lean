import Collatz.Community.Ledger.WalletCriticalBookTransfer
import Collatz.Community.Ledger.WalletCriticalBookDisjoint
import Collatz.Community.Ledger.WalletRay29DualTransfer
namespace CollatzConjecture.WalletRay29CatalogTransfer
open WalletCriticalSampleCheck (Row Sheet axis)
open WalletCriticalSampleRows (r29)
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (rank)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open Row314Ray29Transfer (B)
open WalletRay29NewResidue (Fresh)
def Hit (t:ℕ):Prop:=∃e∈r29,∃u,t=e.r+2^e.d*u
theorem separate {t:ℕ} (hit:Hit t):¬Row314Ray29Starts.Covered t ∧ ¬Row314Ray29Pivots.Covered t ∧ ¬Ray29SecondTransfer.Hit t ∧ ¬Fresh t:=by
  obtain ⟨e,mem,u,rfl⟩:=hit;exact WalletCriticalBookDisjoint.separate mem u
theorem ticket {P:ℕ→Prop} (inv:Inv P) {t:ℕ} (hit:Hit t):Below rank P (B t)→Q P (B t):=by
  obtain ⟨e,mem,u,rfl⟩:=hit
  apply (Row314CriticalHead.step inv _).mp
  exact WalletCriticalBookTransfer.full (z:=.r29) inv mem u (by intro h;contradiction)
def Remaining (P:ℕ→Prop):=∀h,(∃j c m,Row314FilteredPairs.Filtered h j c m) →
    (∀t,parent h=B t→¬Row314Ray29Starts.Covered t ∧ ¬Row314Ray29Pivots.Covered t ∧ ¬Ray29SecondTransfer.Hit t ∧ ¬Fresh t ∧ ¬Hit t) →
    Below rank P (parent h)→Q P (parent h)
theorem reduce {P:ℕ→Prop} (inv:Inv P):WalletRay29DualTransfer.Remaining P↔Remaining P:=by
  constructor
  · intro prev h need no;exact prev h need fun t e=>⟨(no t e).1,(no t e).2.1,(no t e).2.2.1,(no t e).2.2.2.1⟩
  · intro rest h need no
    by_cases ex:∃t,parent h=B t ∧ Hit t
    · obtain ⟨t,e,hit⟩:=ex;rw [e];exact ticket inv hit
    exact rest h need fun t e=>⟨(no t e).1,(no t e).2.1,(no t e).2.2.1,(no t e).2.2.2,fun hit=>ex ⟨t,e,hit⟩⟩
theorem open_steps_iff:(NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne:=
    WalletRay29DualTransfer.open_steps_iff.trans (reduce OneFamilyChainEndToEnd.reachesOne_shortcut_invariant)
#print axioms ticket
#print axioms separate
#print axioms open_steps_iff
end CollatzConjecture.WalletRay29CatalogTransfer
