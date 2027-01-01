import Collatz.Community.Ledger.Row314Shared33WordGrant
import Collatz.Community.Ledger.Row314Shared33LastInterior

namespace CollatzConjecture.Row314Shared33JoinedClient
open Row314Shared33Dispatch
open Row314RunOneSourceOriginalClient (Witness)

/-- Any complete original ternary proof gives the witness at every exact-row parameter. -/
theorem original_witness (proof : Covered 0 1) (v : ℕ) :
    Witness (1663047180191876914 + 2077601987473440768 * v) :=
  Row314Shared33DispatchClient.original_witness proof v

/-- This actual final-stage leaf uses its original donor in crossed orientation. -/
theorem crossed_leaf : Covered 286045952 1162261467 :=
  Covered.at45 Row314Shared33LastInterior.original_grant

#print axioms original_witness
#print axioms crossed_leaf
end CollatzConjecture.Row314Shared33JoinedClient
