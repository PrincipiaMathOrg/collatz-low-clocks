import Collatz.Community.Ledger.Row314LineNineWitness
import Collatz.Community.Ledger.Row314LineNinePrice
import Collatz.Community.Ledger.Row314LineNineReady

/-! # Line (3,7,2) n = 2 mod 9: whole-line support, unconditional

`Row314LineNineWitness.supports` with its two hypotheses discharged: the buyer price by
`Row314LineNinePrice.price` and the helper premise by `Row314LineNineReady.ready`. -/

namespace CollatzConjecture.Row314LineNineClosed

/-- **Whole-line support** of `B m = 83382330748690 + 190210142896128*m` at the original price. -/
theorem supports : ∀ m, Row314CertifiedBudgetRank.Supports Row314PrepaidFrontier.old
    (83382330748690 + 190210142896128 * m)
    (Row314PrepaidFrontier.old (83382330748690 + 190210142896128 * m)) :=
  Row314LineNineWitness.supports (fun t => Row314LineNinePrice.price t) Row314LineNineReady.ready

end CollatzConjecture.Row314LineNineClosed

#print axioms CollatzConjecture.Row314LineNineClosed.supports
