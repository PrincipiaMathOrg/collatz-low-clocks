import Collatz.Community.Ledger.TriplingClockSixOneThreeIntervalReplay
import Collatz.Community.Ledger.TriplingSixReceiverPurchaseFailures

/-! # The physical clock-seven (2,4) paired purchase that the clock-six 6B charge breaks

Findings n-db7fffeda8: in `TriplingDepthSevenFourthProfile.Paired.Checks`, the paired tree for
zero-based cap index 12 and zero-based route 60 makes a reverse purchase at the end of the prefix
`HHOHOHHHOOOOOHOHODDIDGOHOOOHHHHOR`. With the original clock-seven index `k = 66171+294912t` the
parent form is `(609835204, 2717908992)` in `t` and the purchased gate is `(115904134, 516560652)`.
The proposed amendment, which charges the class `1702 mod 2304` by the factor six, breaks exactly
this purchase, and only on the sub-progression `t = 24+64j`. This file certifies that.

* `prefixReachesGate` replays the published prefix with the `move`/`walk` checker of
  `TriplingIntervalChargedExcept` (`D=0, H=1, O=2, I=3, G=4, R=5`) under the trivial affordability
  oracle, and lands exactly on `(115904134, 516560652)`, the result of the final reverse purchase.
  It depends on no axioms.
* `gate_admitted`, `gate_fee`, `old_purchase_passed`: R6 permits the gate form at fee five, and
  `5 c < B` holds on the whole leaf, so the purchase was sound before the amendment.
* `charge_exactly`: the gate meets the charged class at `t` exactly when `t % 64 = 24`.
* `parentOnCharged`, `gateOnCharged`: on `t = 24+64j` the parent is `65839651012+173946175488j`
  and the gate is `12513359782+33059881728j`.
* `physical`: on that progression the parent is physical, `B = 4u` with
  `u = 16459912753+43486543872j`, `81u = 1+128v` with `v = 10416038539+27518828544j` odd, and
  `B % 9 = 1`, `B % 4 = 0`.
* `parent_unmarked`, `gate_marked`: the surcharge misses the parent (it is `964 mod 2304`) and
  marks the gate at every cofactor. `gate_off_clock_two`: the gate is `46 mod 72`, so the separate
  clock-two surcharge on `55 mod 72` does not explain this failure.
* `parent_admitted`, `parent_fee_one`, `parent_price`: R6 permits the whole parent form at fee one,
  so every `W` with `Prices referenceRule W` and `W ≥ id` has `W B = B` on the progression.
* `slack`: `6c = B + (9240507680+24413114880j)`, so `6c > B` with that exact margin.
* `below_cannot_buy` and `below_cannot_buy_at_R6`: under the surcharged weight, the parent keeps
  its price `B` while the gate costs at least `6c > B`, so the strict Below hypothesis at the
  original parent cannot buy this edge, at any cofactor.

What this does not show: the statement is about this one edge of this one leaf. The full retained
clock-seven `(d,D)=(2,4)` profile could have another proof, with a replacement word or a larger
parent wallet. The eleven other charged intersections that n-db7fffeda8 reports as passing, and
the rest of `Paired.Checks` and `Funding.Checks`, are not re-checked here. Part lean-c6c0a9a97bd3. -/

namespace CollatzConjecture.TriplingSevenPairedChargeFailure

open TriplingIntervalChargedExcept (Form walk)
open TriplingAffinePriceBank (Rule Prices)
open TriplingClockSixOneThreeIntervalReplay (referenceRule)
open TriplingSixReceiverPurchaseFailures (surcharged)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- `HHOHOHHHOOOOOHOHODDIDGOHOOOHHHHOR`, the published prefix of route 60, cap index 12. -/
def prefixWord : List ℕ :=
  [1,1,2,1,2,1,1,1,2,2,2,2,2,1,2,1,2,0,0,3,0,4,2,1,2,2,2,1,1,1,1,2,5]

/-- The prefix carries the original parent form to the purchased gate form. -/
theorem prefixReachesGate :
    walk (fun _ => true) (609835204, 2717908992) prefixWord = some (115904134, 516560652) := by
  rfl

/-- R6 permits the gate form, at fee five. -/
theorem gate_admitted : referenceRule.permit (115904134, 516560652) = true := by decide

theorem gate_fee : referenceRule.fee (115904134, 516560652) = 5 := by decide

/-- The old purchase passes on the whole leaf: `5c < B` in both coordinates. -/
theorem old_purchase_passed : 5 * 115904134 < 609835204 ∧ 5 * 516560652 ≤ 2717908992 := by
  norm_num

/-- The charge meets this gate at exactly the cofactors `t = 24+64j`. -/
theorem charge_exactly (t : ℕ) :
    (115904134 + 516560652 * t) % 2304 = 1702 ↔ t % 64 = 24 := by
  constructor <;> intro h <;> omega

theorem parentOnCharged (j : ℕ) :
    609835204 + 2717908992 * (24 + 64 * j) = 65839651012 + 173946175488 * j := by ring

theorem gateOnCharged (j : ℕ) :
    115904134 + 516560652 * (24 + 64 * j) = 12513359782 + 33059881728 * j := by ring

/-- The parent is physical on the whole charged progression. -/
theorem physical (j : ℕ) :
    65839651012 + 173946175488 * j = 4 * (16459912753 + 43486543872 * j) ∧
    81 * (16459912753 + 43486543872 * j) = 1 + 128 * (10416038539 + 27518828544 * j) ∧
    (10416038539 + 27518828544 * j) % 2 = 1 ∧
    (65839651012 + 173946175488 * j) % 9 = 1 ∧
    (65839651012 + 173946175488 * j) % 4 = 0 :=
  ⟨by ring, by ring, by omega, by omega, by omega⟩

/-- The surcharge misses the parent. -/
theorem parent_unmarked (j : ℕ) : (65839651012 + 173946175488 * j) % 2304 ≠ 1702 := by omega

/-- The surcharge marks the gate, at every cofactor. -/
theorem gate_marked (j : ℕ) : (12513359782 + 33059881728 * j) % 2304 = 1702 := by omega

/-- The gate is `46 mod 72`, off the clock-two charged class `55 mod 72`. -/
theorem gate_off_clock_two (j : ℕ) : (12513359782 + 33059881728 * j) % 72 = 46 := by omega

/-- Six times the gate exceeds the parent by this exact margin. -/
theorem slack (j : ℕ) :
    6 * (12513359782 + 33059881728 * j)
      = (65839651012 + 173946175488 * j) + (9240507680 + 24413114880 * j) := by ring

/-- R6 permits the whole parent form, at fee one. -/
theorem parent_admitted : referenceRule.permit (65839651012, 173946175488) = true := by decide

theorem parent_fee_one : referenceRule.fee (65839651012, 173946175488) = 1 := by decide

/-- Any rank that prices R6 and is at least the identity gives the parent its own value. -/
theorem parent_price {W : ℕ → ℕ} (prices : Prices referenceRule W) (floor : ∀ n, n ≤ W n)
    (j : ℕ) : W (65839651012 + 173946175488 * j) = 65839651012 + 173946175488 * j := by
  have h := prices (65839651012, 173946175488) j parent_admitted
  rw [parent_fee_one] at h
  have h2 : W (65839651012 + 173946175488 * j) ≤ 1 * (65839651012 + 173946175488 * j) := h
  have h3 := floor (65839651012 + 173946175488 * j)
  omega

/-- The failure: under the surcharged weight the gate costs strictly more than the parent, so the
strict Below hypothesis at the original parent cannot buy this edge, at any cofactor. -/
theorem below_cannot_buy {W : ℕ → ℕ}
    (parentPaid : ∀ j, W (65839651012 + 173946175488 * j) = 65839651012 + 173946175488 * j)
    (j : ℕ) :
    surcharged W (65839651012 + 173946175488 * j)
      < surcharged W (12513359782 + 33059881728 * j) := by
  have hp : surcharged W (65839651012 + 173946175488 * j) = 65839651012 + 173946175488 * j := by
    simp only [surcharged, if_neg (parent_unmarked j)]
    exact parentPaid j
  have hg : 6 * (12513359782 + 33059881728 * j)
      ≤ surcharged W (12513359782 + 33059881728 * j) := by
    simp only [surcharged, if_pos (gate_marked j)]
    exact le_max_right _ _
  have := slack j
  omega

/-- The same failure for every rank that prices R6 and is at least the identity. -/
theorem below_cannot_buy_at_R6 {W : ℕ → ℕ} (prices : Prices referenceRule W)
    (floor : ∀ n, n ≤ W n) (j : ℕ) :
    surcharged W (65839651012 + 173946175488 * j)
      < surcharged W (12513359782 + 33059881728 * j) :=
  below_cannot_buy (parent_price prices floor) j

end CollatzConjecture.TriplingSevenPairedChargeFailure

#print axioms CollatzConjecture.TriplingSevenPairedChargeFailure.prefixReachesGate
#print axioms CollatzConjecture.TriplingSevenPairedChargeFailure.physical
#print axioms CollatzConjecture.TriplingSevenPairedChargeFailure.charge_exactly
#print axioms CollatzConjecture.TriplingSevenPairedChargeFailure.parent_price
#print axioms CollatzConjecture.TriplingSevenPairedChargeFailure.below_cannot_buy_at_R6
