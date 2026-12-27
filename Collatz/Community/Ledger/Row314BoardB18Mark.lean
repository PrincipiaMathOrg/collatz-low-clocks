import Collatz.Community.Ledger.Row314BoardB18MarkedWitness
import Collatz.Community.Ledger.Row314BoardB18IssuerClosed

namespace CollatzConjecture.Row314BoardB18Mark

open Row314CommonRank (parent Guard)
open Row314NestedSiblingRule (Mark Base)
open Row314BoardB18IssuerKeep (Hull)

abbrev buyer (j : ℕ) := 129265426+150994944*j

/-- The stated owner of any original terminal on the B18 row has the physical
chart determined by the original selector and Keep licence. -/
theorem at_issuer {j h : ℕ} (phase : h%8=7)
    (keep : Row314TwoFamilyIndependentPointed.Keep (parent h))
    (term : Row314CostedPointed.terminal h (buyer j)) :
    Hull (parent h) (buyer j) :=
  Row314BoardB18MarkedWitness.at_issuer Row314BoardB18IssuerClosed.complete phase keep term

/-- Retains the actual residual and its actual terminal for the mixed first-failure argument. -/
theorem required (j : ℕ) (extra : ℕ → Prop) (mark : Mark extra (buyer j)) :
    ∃ h, Guard h ∧ Base extra h ∧ h%8=7 ∧ Row314CostedPointed.terminal h (buyer j) ∧
         Hull (parent h) (buyer j) :=
  Row314BoardB18MarkedWitness.required Row314BoardB18IssuerClosed.complete j extra mark

#print axioms at_issuer
#print axioms required
end CollatzConjecture.Row314BoardB18Mark
