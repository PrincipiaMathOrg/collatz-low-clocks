import Collatz.Community.Ledger.FifthShieldContacts
import Collatz.Community.Ledger.FifthRowBook

namespace CollatzConjecture.FifthShieldEndpoint
open FifthShieldContacts (q b d)
open FifthRowBook (select)
open TriplingAffineRoute (Form value)
open EightGateMixedRow (source)
set_option maxRecDepth 36000
set_option maxHeartbeats 2400000

def gate : Form := (9197650,14155776)

theorem selected (t : ℕ) : select (q t)=FifthRowSheetB.row11 := by
  have eq : q t%486=197 := by unfold q;omega
  unfold select
  rw [eq]
  rfl

theorem endpoint (t : ℕ) :
    gate∈(select (q t)).endpoints ∧
    value gate (q t/(select (q t)).old.step)=b t ∧
    (select (q t)).endpoints.length=32 := by
  rw [selected]
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  change 9197650+14155776*(q t/54)=b t
  unfold q b;omega

theorem remaining {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ)
    (helper : P (d t) ↔ P (9*d t-1))
    (rest : ∀ f∈(select (q t)).endpoints, f≠gate →
      let n:=value f (q t/(select (q t)).old.step)
      P n ↔ P (9*n-1)) :
    P (source (q t)) ↔ P (9*source (q t)-1) := by
  apply FifthRowBook.exact_endpoints inv
  intro f mem
  by_cases eq : f=gate
  · rw [eq,(endpoint t).2.1]
    exact FifthShieldContacts.purchase inv t helper
  exact rest _ mem eq

#print axioms endpoint
#print axioms remaining
end CollatzConjecture.FifthShieldEndpoint
