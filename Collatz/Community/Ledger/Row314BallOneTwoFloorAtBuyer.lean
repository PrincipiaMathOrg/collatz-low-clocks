import Collatz.Community.Ledger.Row314BallOneTwoFloor
import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Row314H2Port
import Collatz.Community.Ledger.AffineHelperChain

/-! # Ball 1 two-Floor family: portable integration at every Middle promotion rank

Data and portable proof: @ryansandford, n-fa7a7b0d61, landed as `Row314BallOneTwoFloor`
(sha fb2b57497aef). For every `z`, `index z = 231479263 + 2^204*3^13*z`, caller
`B = parent (index z) = 66666027826 + 2^209*3^15*z`, helpers
`D = 7892904754 + 2^177*3^35*z`, `E = 51972747058 + 2^169*3^40*z` (literal unit Floor receivers).

Every statement is for an arbitrary promotion predicate `E`, i.e. at `Row314MiddleRaise.weight E L`.
`Row314BuyerFootprints.weight L` is by definition `Row314MiddleRaise.weight (Allowed L) L`, and
`Row314BuyerFootprints.Remaining L P` is `Row314TariffBottom.Sparse (weight L) Shield (Kept L) Checked P`,
so `sparse_iff_unselected` is the cut at the Buyer rank; it is stated generically because the hosted
runner cannot currently build the Buyer/Transfer/Circuit modules (missing upstream sources).

* `sparse_iff_unselected`: removing the whole family from any tariff-bottom callback on the same rank.
* `middle_explicit`, `middle_remaining_iff`, `middle_open_steps_iff_remaining`: the cut on
  `Row314MiddleFootprints.Remaining` (the campaign entry point), the family being inside its explicit set.
* `explicit_every`, `not_replayed`: the family is companion five, Keep, never Promoted (Floor), nonspecial,
  not Six, not Checked, and outside `Row314H2Port.Replayed`, at every `E`.
* `ballChain`, `ballChain_valid`, `ballChain_small`, `helpers_cheaper`: the path as an `AffineHelperChain`
  literal with both helpers strictly cheaper than the caller at every `Row314MiddleRaise.weight E L`;
  these are exactly the premises of `Row314CircuitPayments.Receipt.chart` and of
  `Row314OrientedTransfers.Available.smaller` at the Buyer weight.
-/

namespace CollatzConjecture.Row314BallOneTwoFloorAtBuyer

open ThreeHeightSixGateCertificates (Form value)
open AffineHelperChain (Chain Hop)
open Row314TariffBottom (parent Goal)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314BallOneTwoFloor (caller first second index caller_index caller_ball first_ball
  second_ball Selected)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

/-- Every literal unit Floor receiver costs exactly its size at every Middle promotion. -/
theorem receiver_unit (E : ℕ → Prop) (L v : ℕ) :
    Row314MiddleRaise.weight E L (Row314IndependentUnitFloor.receiver v) =
      Row314IndependentUnitFloor.receiver v := by
  rw [Row314MiddleRaise.weight_eq (fun hit => hit.2.2.2.1 (Row314IndependentUnitFloor.floor v)) L]
  exact Row314IndependentUnitFloor.receiver_weight L v

/-! ## Removing the family from any tariff-bottom callback on the same rank -/

theorem sparse_iff_unselected {P E F K Extra : ℕ → Prop} {L : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314TariffBottom.Sparse (Row314MiddleRaise.weight E L) F K Extra P ↔
    Row314TariffBottom.Sparse (Row314MiddleRaise.weight E L) F K (fun h => Extra h ∨ Selected h) P := by
  constructor
  · intro original h tight special six paid rest
    exact original h tight special six paid (fun old => rest (Or.inl old))
  · intro smaller h tight special six paid old
    by_cases hit : Selected h
    · obtain ⟨z, rfl⟩ := hit
      exact Row314BallOneTwoFloor.pay inv z
    · exact smaller h tight special six paid (fun both => both.elim old hit)

/-! ## Location of the family -/

theorem five (z : ℕ) : index z % 8 = 7 := by
  unfold index; omega

theorem explicit_every (E : ℕ → Prop) (z : ℕ) :
    Row314TariffBottom.Tight Shield
      (fun b => Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors
        Row314TwoFamilyIndependentFootprints.Donors b ∧ ¬Row314MiddleRaise.Promoted E b) (index z) ∧
    index z % 32768 ≠ 20871 ∧ ¬Row314CompSixCuts.Six (index z) ∧ ¬Checked (index z) :=
  Row314BallOneTwoFloor.explicit z

theorem not_replayed (z : ℕ) : ¬Row314H2Port.Replayed (index z) := by
  rintro ⟨k, e, _⟩
  unfold index at e
  omega

/-! ## The cut on `Row314MiddleFootprints.Remaining` -/

theorem middle_explicit (z : ℕ) : Row314MiddleFootprints.Explicit (index z) :=
  Row314BallOneTwoFloor.explicit (E := Row314MiddleFootprints.Allowed) z

def MiddleRemaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314MiddleFootprints.Explicit h →
    ¬Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h → ¬Selected h →
      Goal (Row314MiddleFootprints.weight L) P h

theorem middle_remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ MiddleRemaining L P := by
  constructor
  · intro old h ex paid _
    exact old h ex.1 ex.2.1 ex.2.2.1 paid ex.2.2.2
  · intro next h tight sp six paid extra
    by_cases cut : Selected h
    · obtain ⟨z, rfl⟩ := cut
      exact Row314BallOneTwoFloor.pay (E := Row314MiddleFootprints.Allowed) inv z
    · exact next h ⟨tight, sp, six, extra⟩ paid cut

theorem middle_open_steps_iff_remaining {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ MiddleRemaining L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans (middle_remaining_iff invariant L)

/-! ## The path as an affine helper chain -/

/-- `T^158 B = T^126 (9D-1)`, `T^177 D = T^169 (9E-1)`, `T^131 E = T^171 (9B-1)`. -/
def ballChain : Chain := ⟨caller, 158, [⟨first, true, 126, 177⟩, ⟨second, true, 169, 131⟩], 171⟩

theorem ballChain_valid : ballChain.Valid := by decide +kernel
theorem ballChain_small : ballChain.Small := by decide +kernel

theorem boundary_values (z : ℕ) :
    ballChain.hops.map (fun hp => value hp.form z) = [value first z, value second z] := rfl

/-- Both helpers are positive, `1 mod 9`, and strictly cheaper than the caller at every Middle promotion. -/
theorem helpers_cheaper (E : ℕ → Prop) (L z : ℕ) :
    ∀ hp ∈ ballChain.hops, 0 < value hp.form z ∧ value hp.form z % 9 = 1 ∧
      Row314MiddleRaise.weight E L (value hp.form z) <
        Row314MiddleRaise.weight E L (parent (index z)) := by
  intro hp mem
  obtain ⟨pos, lt, nine⟩ := AffineHelperChain.Chain.small_values ballChain_small z hp mem
  have callerW : Row314MiddleRaise.weight E L (value caller z) = value caller z := by
    rw [caller_ball]; exact receiver_unit _ L _
  have helperW : Row314MiddleRaise.weight E L (value hp.form z) = value hp.form z := by
    simp only [ballChain, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · show Row314MiddleRaise.weight E L (value first z) = value first z
      rw [first_ball]; exact receiver_unit _ L _
    · show Row314MiddleRaise.weight E L (value second z) = value second z
      rw [second_ball]; exact receiver_unit _ L _
  refine ⟨pos, nine, ?_⟩
  rw [← caller_index, helperW, callerW]
  exact lt

#print axioms receiver_unit
#print axioms sparse_iff_unselected
#print axioms explicit_every
#print axioms not_replayed
#print axioms middle_explicit
#print axioms middle_remaining_iff
#print axioms middle_open_steps_iff_remaining
#print axioms ballChain_valid
#print axioms ballChain_small
#print axioms helpers_cheaper

end CollatzConjecture.Row314BallOneTwoFloorAtBuyer
