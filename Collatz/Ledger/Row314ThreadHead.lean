import Collatz.Ledger.Row314CriticalHead
import Collatz.Ledger.Row314OriginalThreads

namespace CollatzConjecture.Row314ThreadHead
open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Active Inv)
open Row314CriticalHead (Head)
open Row314CommonRank (parent Below)
open Row314ResidualBuyerRank (rank)
open Row314OriginalThreads (Walk seven)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8192

/-- No real buyer can be entry 7 at any even parameter. The general
walk exclusion permits gates across different physical books. -/
def Reduced (h : ℕ) : Prop :=
  Head h ∧ (∀ t, parent h≠seven t) ∧
  (old (parent h)=L*parent h → ¬Walk (parent h) (parent h) (9*parent h-1))

theorem keep {h} (hd : Head h) (active : Active old (parent h)) : Reduced h := by
  refine ⟨hd,?_,fun eq path => path.paid eq active⟩
  intro t addr
  rw [addr] at active
  exact Row314OriginalThreads.even_seven t active

theorem seven_payment {P : ℕ → Prop} (inv : Inv P) (t : ℕ) :
    Below rank P (seven t) → Q P (seven t) := by
  intro below
  by_contra bad
  apply Row314OriginalThreads.even_seven t
  apply (Row314CriticalHead.active_iff _).mpr
  exact ⟨⟨by unfold seven; omega,by unfold seven; omega⟩,P,inv,below,bad⟩

theorem walk_payment {P : ℕ → Prop} (inv : Inv P) {b : ℕ}
    (price : old b=L*b) (path : Walk b b (9*b-1)) :
    Below rank P b → Q P b :=
  (Row314CriticalHead.step inv b).mp (fun below => path.labels inv price below)

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Reduced h → Below rank P (parent h) → Q P (parent h)

/-- This uses exactly the rank and clauses of Ray40ThreeGates. -/
theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  refine Row314Ray40ThreeGates.open_steps_iff.trans ⟨?_,?_⟩
  · intro all h rd
    exact all h rd.1.1 rd.1.2.1 rd.1.2.2
  intro rest h src unpaid veto below
  by_contra bad
  have act : Active old (parent h) := (Row314CriticalHead.active_iff _).mpr
    ⟨⟨by unfold parent; omega,by unfold parent; omega⟩,ReachesOne,invariant,below,bad⟩
  exact bad (rest h (keep ⟨src,unpaid,veto⟩ act) below)

theorem active_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ h, Reduced h → ¬Active old (parent h)) := by
  refine Row314CriticalHead.head_iff.trans ⟨fun all h rd => all h rd.1,?_⟩
  exact fun none h hd act => none h (keep hd act) act

#print axioms seven_payment
#print axioms walk_payment
#print axioms open_steps_iff
#print axioms active_iff
end CollatzConjecture.Row314ThreadHead
