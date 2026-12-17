import Collatz.Community.Ledger.Row314BoardB19MarkedWitness
import Collatz.Community.Ledger.Row314BoardB19IssuerClosed

namespace CollatzConjecture.Row314BoardB19Mark

open Row314CommonRank (parent Guard)
open Row314NestedSiblingRule (Mark Base)

abbrev buyer (j : ℕ) := 53767954+301989888*j

/-- The stated owner of any original terminal on the B19 row has the physical
chart determined by the original selector and Keep licence. -/
theorem at_issuer {j h : ℕ} (phase : h%8=7)
    (keep : Row314TwoFamilyIndependentPointed.Keep (parent h))
    (term : Row314CostedPointed.terminal h (buyer j)) :
    ∃ z, parent h=11570+32768*z ∧ buyer j=82944*parent h+75538 :=
  Row314BoardB19MarkedWitness.at_issuer Row314BoardB19IssuerClosed.complete phase keep term

/-- Retains the actual residual and its actual terminal for the mixed first-failure argument. -/
theorem required (j : ℕ) (extra : ℕ → Prop) (mark : Mark extra (buyer j)) :
    ∃ h z, Guard h ∧ Base extra h ∧ h%8=7 ∧ Row314CostedPointed.terminal h (buyer j) ∧
           parent h=11570+32768*z ∧ buyer j=82944*parent h+75538 :=
  Row314BoardB19MarkedWitness.required Row314BoardB19IssuerClosed.complete j extra mark

#print axioms at_issuer
#print axioms required
end CollatzConjecture.Row314BoardB19Mark
