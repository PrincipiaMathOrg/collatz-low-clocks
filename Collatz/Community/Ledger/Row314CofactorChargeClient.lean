import Collatz.Community.Ledger.Row314Exact62MixedCharge
import Collatz.Community.Ledger.Row314Exact64Charge

namespace CollatzConjecture.Row314CofactorChargeClient
open Row314CofactorCharge (reading)
open Row314CommonRank (parent Paid Below)

/-- Use the coefficient at the actual issuer to buy the comparison on the complete mixed progression. -/
theorem original_issuer {h t : ℕ} (addr : parent h = Row314Exact62MixedCharge.issuer t)
    (see : reading 675946192951985873460479794 74 10 294 12 1 (parent h)) :
    Paid Row314Exact62MixedCharge.stock h :=
  Row314Exact62MixedCharge.paid t h addr (addr ▸ see)

/-- Use the coefficient at the physical buyer to invoke the whole original signed run. -/
theorem original_buyer {b : ℕ} {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (see : reading 0 0 0 (82+576*26974251279251552843) 72 2 b)
    (cheaper : Below Row314CriticalOriginal.old P b) : P b ↔ P (9*b-1) :=
  Row314Exact64Charge.paid inv see cheaper

#print axioms original_issuer
#print axioms original_buyer
end CollatzConjecture.Row314CofactorChargeClient
