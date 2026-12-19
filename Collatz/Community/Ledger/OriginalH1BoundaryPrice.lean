import Collatz.Community.Ledger.OriginalH1BoundaryWitness
import Collatz.Community.Ledger.OriginalH1DeepCallback
import Collatz.Community.Ledger.Row314BatchCrossedShield
namespace CollatzConjecture.OriginalH1BoundaryPrice
open OriginalH1BoundaryWitness (buyer q)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
abbrev Mark (extra : ℕ→Prop) := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra
noncomputable abbrev cost (extra : ℕ→Prop) := Row314CostedPointed.weight Row314FootRank.high fee Shield Keep extra
theorem unmarked (extra : ℕ→Prop) (t : ℕ) : ¬Mark extra (buyer t) :=by
  apply OriginalH1DeepCallback.unmarked
  apply (OriginalH1WideData.address (q t)).mp
  rw [(OriginalH1BoundaryWitness.exact_depth t).1]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by decide : 17≤19)) _
theorem price (extra : ℕ→Prop) (t : ℕ) :
    cost extra (buyer t)=Row314CostedPointed.K*(2^30*buyer t) := by
  classical
  have clear : ¬Mark extra (buyer t) := unmarked extra t
  exact (Row314CostlyTerminalLift.at_retained clear).trans
    (congrArg (fun x=>Row314CostedPointed.K*x)
      (shield_stock (OriginalH1BoundaryWitness.shape t).2.2.1 (OriginalH1BoundaryWitness.shield t)))

#print axioms price
end CollatzConjecture.OriginalH1BoundaryPrice
