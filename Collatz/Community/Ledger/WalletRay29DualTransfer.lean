import Collatz.Community.Ledger.WalletCriticalOriginalTickets
import Collatz.Community.Ledger.WalletRay29NewResidue
namespace CollatzConjecture.WalletRay29DualTransfer
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (rank)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open Row314Ray29Transfer (B)
open WalletRay29NewResidue (Fresh)
theorem live {P:ℕ→Prop} {t:ℕ} (inv:Inv P) (f:Fresh t):
    Below rank P (B t)→Q P (B t):=by
  apply (Row314CriticalHead.step inv _).mp
  have p:WalletCriticalSeeds.x false 0 (t/2^206)=t:=by
    change 13+2^(206+8*0)*(t/2^206)=t
    have eq:t%2^206=13:=f
    change 13+2^206*(t/2^206)=t
    calc
      _=t%2^206+2^206*(t/2^206):=congrArg (fun n:ℕ=>n+2^206*(t/2^206)) eq.symm
      _=t:=Nat.mod_add_div t _
  have buy:=WalletCriticalOriginalTickets.full inv false (t/2^206)
  rw [p] at buy;exact buy
def Remaining (P:ℕ→Prop):=
  ∀ h, (∃ j c m, Row314FilteredPairs.Filtered h j c m) →
    (∀ t,parent h=B t → ¬Row314Ray29Starts.Covered t ∧ ¬Row314Ray29Pivots.Covered t ∧ ¬Ray29SecondTransfer.Hit t ∧ ¬Fresh t) →
    Below rank P (parent h) → Q P (parent h)
theorem reduce {P:ℕ→Prop} (inv:Inv P):Ray29SecondTransfer.Remaining P ↔ Remaining P:=by
  constructor
  · intro prev h needed exclude
    exact prev h needed (fun t e=>⟨(exclude t e).1,(exclude t e).2.1,(exclude t e).2.2.1⟩)
  · intro rest h needed exclude
    by_cases x:∃t,parent h=B t ∧ Fresh t
    · obtain ⟨t,e,good⟩:=x;rw [e];exact live inv good
    exact rest h needed (fun t e=>⟨(exclude t e).1,(exclude t e).2.1,(exclude t e).2.2,fun fresh=>x ⟨t,e,fresh⟩⟩)
theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Ray29SecondTransfer.open_steps_iff.trans (reduce OneFamilyChainEndToEnd.reachesOne_shortcut_invariant)
#print axioms live
#print axioms open_steps_iff
end CollatzConjecture.WalletRay29DualTransfer
