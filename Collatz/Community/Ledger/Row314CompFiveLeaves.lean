-- Row314CompFiveLeaves (part lean-a426ff85ff29).
-- The `leaves` hypothesis of Row314DecoupledRank (off_keep_compFive_paid, coupled_collatz_iff,
-- coupled_open_steps_iff) holds unconditionally for P = ReachesOne. Buyer is antitone in `cheap`:
-- a buyer for `fun _ => True` is a buyer for Row314CompFiveData.Foot, and Row314CompFiveData.paid
-- already pays every header node against Foot buyers. No companion-six gate is used.
import Collatz.Community.Ledger.Row314CompFiveData
import Collatz.Community.Ledger.Row314EnvelopeSelector
import Collatz.Community.Ledger.ThreeRow303Closed

namespace CollatzConjecture.Row314CompFiveLeaves
open Row314EnvelopeSelector (HeaderPaid)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- Every header node, paid against any buyer set (cheap = True), for any invariant `P`. -/
theorem leaves_of_inv {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    HeaderPaid (fun _ => True) P Row314CompFiveData.header :=
  fun i d hit u buy =>
    Row314CompFiveData.paid inv i d hit u (fun c _ h1 h2 h3 => buy c trivial h1 h2 h3)

/-- The `leaves` hypothesis of `Row314DecoupledRank`, discharged. -/
theorem leaves : HeaderPaid (fun _ => True) ReachesOne Row314CompFiveData.header :=
  leaves_of_inv invariant

#print axioms leaves_of_inv
#print axioms leaves
end CollatzConjecture.Row314CompFiveLeaves
