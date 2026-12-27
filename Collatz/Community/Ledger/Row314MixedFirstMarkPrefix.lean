import Collatz.Community.Ledger.Row314MixedFirstMark
import Collatz.Community.Ledger.Row314BoardAxisMark

namespace CollatzConjecture.Row314MixedFirstMark
open Row314CriticalTransfer (Active)
open Row314CriticalOriginal (old)
open OneFamilyChainEndToEnd (V)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- An active winning Three buyer on the axis prefix must use the unique
original M331 marked parameter supplied by the catalogue selector. -/
theorem prefix_parameter {j : ℕ} (active : Active old (204762898+301989888*j))
    (wins : old (204762898+301989888*j) ≤ 2*V (204762898+301989888*j)) :
    ∃ s, j=6368461+10077696*s :=
  Row314BoardAxisMark.required_parameter j Extra (actual_mark active wins).2.2

#print axioms prefix_parameter
end CollatzConjecture.Row314MixedFirstMark
