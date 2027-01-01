import Collatz.Community.Ledger.Row314NestedPhysicalSupport
import Collatz.Community.Ledger.Row314OwnerFloorDiscount
import Collatz.Community.Ledger.AffineHelperChain

/-! # Exact Local-style payment directly at the actual selected owner

The direct-owner form of `Row314OneTripleLocalPayment.pay_of_local`
(n-1875f6260e, fourth success case): given the actual selected owner
`Row314NestedSiblingRule.Owner extra i d h z`, a chain `C` whose caller value
`c = value C.caller t` is itself marked, and every hop a `Used i z` terminal
of that owner with `Floor (parent h)` or off-Shield, the chain pays `Q P c`
under `Below (price extra) P c`. Helpers inherit the owner's
`floor_mark`/`unshielded_mark` unit price; no `Ray`/`Bounds` certificate and
no assumptions on other owners are needed. `chain1430` certifies the
representative owner-1430 cell `u = 394218 mod 2^20` (one backwards hop).
-/

namespace CollatzConjecture.Row314DirectOwnerPayment

open ThreeHeightSixGateCertificates (value)
open Row314CommonRank (Below parent)
open Row314NestedSiblingRule (Owner Mark price)
open Row314OwnerFloorDiscount (Floor)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CompFiveGraph (Used)
open Row314EnvelopePaths (Claim)
open AffineHelperChain (Chain)
open ThreeLowPairRank (Q)

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

/-- **Direct-owner Local-style payment.** The caller `c = value C.caller t`
is retained as marked; every hop is a `Used i z` terminal of the actual
owner `h` and is eligible either by the owner's `Floor (parent h)` or by
being off the `Shield`. Then `Q P c` under `Below (price extra) P c`. -/
theorem pay_of_owner {extra P : ℕ → Prop}
    (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {i h z t : ℕ} {d : Claim} {C : Chain}
    (owner : Owner extra i d h z)
    (cmark : Mark extra (value C.caller t))
    (valid : C.Valid) (small : C.Small)
    (used : ∀ g ∈ C.hops, Used i z (value g.form t))
    (eligible : ∀ g ∈ C.hops,
      Floor (parent h) ∨ ¬ Shield (value g.form t))
    (below : Below (price extra) P (value C.caller t)) :
    Q P (value C.caller t) := by
  classical
  have callerPrice : price extra (value C.caller t) = value C.caller t :=
    Row314CostlyTerminalLift.at_discount cmark
  obtain ⟨guard, res, five, chosen⟩ := owner
  apply C.pay inv valid t _ below
  intro g mem
  have tagged : Mark extra (value g.form t) := by
    rcases eligible g mem with floor | outside
    · exact Row314OwnerFloorDiscount.floor_mark guard res five floor chosen (used g mem)
    · exact Row314OwnerFloorDiscount.unshielded_mark inc guard res five chosen
        (used g mem) outside
  have helperPrice : price extra (value g.form t) = value g.form t :=
    Row314CostlyTerminalLift.at_discount tagged
  obtain ⟨positive, smaller, residue⟩ := C.small_values small t g mem
  exact ⟨positive, residue, (helperPrice.trans_lt smaller).trans_eq callerPrice.symm⟩

/-- The representative owner-1430 cell of n-1875f6260e: caller
`68572886827627666 + 182395784908505088z` (slope `81 * 2^51`), one backwards
helper `1071451356681682 + 2849934139195392z` (slope `81 * 2^45`) at clock
45 on both arms, caller clocks 51. -/
def chain1430 : Chain :=
  ⟨⟨68572886827627666, 182395784908505088⟩, 51,
    [⟨⟨1071451356681682, 2849934139195392⟩, true, 45, 45⟩], 51⟩

theorem chain1430_valid : chain1430.Valid := by decide +kernel

theorem chain1430_small : chain1430.Small := by decide +kernel

end CollatzConjecture.Row314DirectOwnerPayment
