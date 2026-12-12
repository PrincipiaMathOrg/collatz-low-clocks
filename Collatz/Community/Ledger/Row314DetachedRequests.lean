import Collatz.Community.Ledger.Row314DetachedData

namespace CollatzConjecture.Row314DetachedRequests

open Row314RequestTree (incoming separate avoid)
open Row314RequestedPromotion (Demand)
open Row314DetachedData (bank Family file ordered ready)
open Row314DirectDemand (Called)
open Row314RequestedShield (Need)

set_option maxRecDepth 100000
set_option maxHeartbeats 150000000

private theorem direct_form {a d : ℕ}
    (clear : bank.run ⟨a,d⟩ (separate ⟨a,d⟩)=true) (t : ℕ) : ¬Family (a+d*t) :=
  fun h => avoid ordered clear h t rfl

theorem tests : Row314DetachedBook.Tests file := by
  refine ⟨ready,ordered,?_,?_,?_⟩
  · intro w gs reg
    cases reg <;> decide +kernel
  · intro b c
    cases c <;> exact direct_form (by decide +kernel) _
  rintro a b ⟨_,f,rs,reg,r,mem,u,_,eqn⟩ hit
  have ok : ∀ r∈rs, bank.run r.gate.form (separate r.gate.form)=true := by
    cases reg <;> decide +kernel
  exact avoid ordered (ok r mem) hit u eqn

theorem free {b} (hit : Family b) : ¬Demand b := Row314DetachedBook.free tests hit

#print axioms tests
#print axioms free
end CollatzConjecture.Row314DetachedRequests
