import Collatz.Community.Ledger.Row314CompFiveLocateChapter1
import Collatz.Community.Ledger.Row314CompFiveSelector

namespace CollatzConjecture.Row314CompFiveLocate
open Row314EnvelopeLocate (Contact)
open ThreeHeightSixGateCertificates (value)

/-- Follow the frozen residue tree to select the precise original DAG leaf. -/
def pick (t : ℕ) : Option Contact := take46 t

/-- The selected parameter is a physical rebase, and the original claim fee is within cap. -/
theorem pick_spec (t : ℕ) : ∃ z, pick t = some z ∧
    Row314CompFiveData.header z.index = some z.claim ∧
    value z.claim.form z.parameter = 2098 + 2304*t ∧ z.claim.fee ≤ Row314CompFiveSelector.cap :=
  spec46 t

#print axioms pick_spec
end CollatzConjecture.Row314CompFiveLocate
