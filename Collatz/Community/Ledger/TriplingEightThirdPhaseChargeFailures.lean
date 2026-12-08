import Collatz.Community.Ledger.TriplingClockSixOneThreeIntervalReplay
import Collatz.Community.Ledger.TriplingSixReceiverPurchaseFailures

/-! # Six physical clock-eight third-phase purchases that the clock-six 6B charge breaks

Findings n-42c17a6146 lists six exact affine progressions in the original R6 third-phase
clock-eight certificate where a recorded purchase stops working once the proposed amendment
charges the class `1702 mod 2304` by the factor six. This file certifies all six.

For each row, with `B = B0+B1*j` the physical parent, `f` its old R6 parent fee and
`c = c0+c1*j` the purchased gate:

* `rowI_permit`, `rowI_fee`: `TriplingClockSixOneThreeIntervalReplay.referenceRule` permits the
  whole parent form and has fee exactly `f` there, both by `decide`. The six fees are
  `1, 1, 1, 5, 4, 9`, as the note states.
* `rowI_unmarked`: the surcharge misses the parent at every cofactor (the parents are
  `19 mod 2304` except row 5, which is `550 mod 2304`).
* `rowI_marked`, `rowI_admissible`: the gate is `1702 mod 2304` and `1 mod 9` at every cofactor.
* `rowI_physical`: the physical equations, `B = 2^d * u` with `d = 0` except `d = 1` on row 5,
  `27u = 1+256v` with the `v` forms of the note, and `v` odd, `B % 9 = 1`, at every cofactor.
* `rowI_over`: `f*B < 6*c` at every cofactor.
* `rowI_fails`: for every `W` with `Prices referenceRule W`, the surcharged weight prices the gate
  strictly above the old parent bound, so `surcharged W B < surcharged W c` at every cofactor, and
  the rank inequality that `Below` needs at `B` for that purchase is false.

The G/R prefixes replay too, under the `move`/`walk` checker of `TriplingIntervalChargedExcept`
(`D=0, H=1, O=2, I=3, G=4, R=5`) with the trivial affordability oracle: `prefixRowOne`,
`prefixRowTwo`, `prefixRowThree` (word `OOHHOOHOOHOOHHHG`, the gate being the argument of the
final `G`), `prefixRowFour` (`OOHHOOHOOHHOHODDIIDG`) and `prefixRowFive`
(`HOOHHOOHOOIIDIIDDIIODDDDDDIR`, the gate being the result of the final `R`). These depend on no
axioms.

The native row 6 word `IIDG` does NOT replay from its listed parent form `(1988371, 3981312)`:
the first `I` needs `a % 3 = 2` and `1988371 % 3 = 1`, so `move … 3` is undefined there. It does
not replay from `3B+2`, `2B`, `9B-1`, or from the native index form `(122131, 124416)` of
`i = 15+32j` either. `nativeStartForm` records what the start would have to be: `IID` lands on the
listed native gate exactly from `(8493308, 17006112)`, which is the unique affine form with that
property. The arithmetic and price rows for row 6 are certified all the same, since they only use
the listed parent and gate forms.

What this does not show: each row is a statement about one edge of one leaf. Nothing here excludes
replacement words, a larger parent wallet, or a different charge factor, and the other
intersections that n-42c17a6146 reports as passing are not re-checked. Part lean-c2c598d88b57. -/

namespace CollatzConjecture.TriplingEightThirdPhaseChargeFailures

open TriplingIntervalChargedExcept (Form walk)
open TriplingAffinePriceBank (Rule Prices)
open TriplingClockSixOneThreeIntervalReplay (referenceRule)
open TriplingSixReceiverPurchaseFailures (surcharged)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- One row of the audit: an R6-permitted parent form off the charged class, a purchased gate on
it, and the old fee beaten by the factor six. -/
theorem row_fails {W : ℕ → ℕ} {B0 B1 f c0 c1 : ℕ}
    (permit : referenceRule.permit (B0, B1) = true)
    (fee : referenceRule.fee (B0, B1) = f)
    (prices : Prices referenceRule W)
    (unmarked : ∀ j, (B0 + B1 * j) % 2304 ≠ 1702)
    (marked : ∀ j, (c0 + c1 * j) % 2304 = 1702)
    (beats : ∀ j, f * (B0 + B1 * j) < 6 * (c0 + c1 * j))
    (j : ℕ) :
    surcharged W (B0 + B1 * j) < surcharged W (c0 + c1 * j) := by
  have hB : W (B0 + B1 * j) ≤ f * (B0 + B1 * j) := by
    have h := prices (B0, B1) j permit
    rw [fee] at h
    exact h
  have hp : surcharged W (B0 + B1 * j) = W (B0 + B1 * j) := by
    simp only [surcharged, if_neg (unmarked j)]
  have hg : 6 * (c0 + c1 * j) ≤ surcharged W (c0 + c1 * j) := by
    simp only [surcharged, if_pos (marked j)]
    exact le_max_right _ _
  have := beats j
  omega

/-- Row 1, Zero cap 5 route 16: parent `425813779+679477248j` at old fee 1, charged gate `85258918+136048896j`. -/
theorem row1_unmarked (j : ℕ) : (425813779 + 679477248 * j) % 2304 ≠ 1702 := by omega

theorem row1_marked (j : ℕ) : (85258918 + 136048896 * j) % 2304 = 1702 := by omega

theorem row1_admissible (j : ℕ) : (85258918 + 136048896 * j) % 9 = 1 := by omega

theorem row1_over (j : ℕ) : 1 * (425813779 + 679477248 * j) < 6 * (85258918 + 136048896 * j) := by omega

theorem row1_physical (j : ℕ) :
    27 * (425813779 + 679477248 * j) = 1 + 256 * (44910047 + 71663616 * j) ∧
    (44910047 + 71663616 * j) % 2 = 1 ∧ (425813779 + 679477248 * j) % 9 = 1 :=
  ⟨by ring, by omega, by omega⟩

theorem row1_permit : referenceRule.permit (425813779, 679477248) = true := by decide

theorem row1_fee : referenceRule.fee (425813779, 679477248) = 1 := by decide

theorem row1_fails {W : ℕ → ℕ} (prices : Prices referenceRule W) (j : ℕ) :
    surcharged W (425813779 + 679477248 * j) < surcharged W (85258918 + 136048896 * j) :=
  row_fails row1_permit row1_fee prices row1_unmarked row1_marked row1_over j

/-- Row 2, Zero cap 5 route 17: parent `199321363+679477248j` at old fee 1, charged gate `39909286+136048896j`. -/
theorem row2_unmarked (j : ℕ) : (199321363 + 679477248 * j) % 2304 ≠ 1702 := by omega

theorem row2_marked (j : ℕ) : (39909286 + 136048896 * j) % 2304 = 1702 := by omega

theorem row2_admissible (j : ℕ) : (39909286 + 136048896 * j) % 9 = 1 := by omega

theorem row2_over (j : ℕ) : 1 * (199321363 + 679477248 * j) < 6 * (39909286 + 136048896 * j) := by omega

theorem row2_physical (j : ℕ) :
    27 * (199321363 + 679477248 * j) = 1 + 256 * (21022175 + 71663616 * j) ∧
    (21022175 + 71663616 * j) % 2 = 1 ∧ (199321363 + 679477248 * j) % 9 = 1 :=
  ⟨by ring, by omega, by omega⟩

theorem row2_permit : referenceRule.permit (199321363, 679477248) = true := by decide

theorem row2_fee : referenceRule.fee (199321363, 679477248) = 1 := by decide

theorem row2_fails {W : ℕ → ℕ} (prices : Prices referenceRule W) (j : ℕ) :
    surcharged W (199321363 + 679477248 * j) < surcharged W (39909286 + 136048896 * j) :=
  row_fails row2_permit row2_fee prices row2_unmarked row2_marked row2_over j

/-- Row 3, Zero cap 5 route 18: parent `652306195+679477248j` at old fee 1, charged gate `130608550+136048896j`. -/
theorem row3_unmarked (j : ℕ) : (652306195 + 679477248 * j) % 2304 ≠ 1702 := by omega

theorem row3_marked (j : ℕ) : (130608550 + 136048896 * j) % 2304 = 1702 := by omega

theorem row3_admissible (j : ℕ) : (130608550 + 136048896 * j) % 9 = 1 := by omega

theorem row3_over (j : ℕ) : 1 * (652306195 + 679477248 * j) < 6 * (130608550 + 136048896 * j) := by omega

theorem row3_physical (j : ℕ) :
    27 * (652306195 + 679477248 * j) = 1 + 256 * (68797919 + 71663616 * j) ∧
    (68797919 + 71663616 * j) % 2 = 1 ∧ (652306195 + 679477248 * j) % 9 = 1 :=
  ⟨by ring, by omega, by omega⟩

theorem row3_permit : referenceRule.permit (652306195, 679477248) = true := by decide

theorem row3_fee : referenceRule.fee (652306195, 679477248) = 1 := by decide

theorem row3_fails {W : ℕ → ℕ} (prices : Prices referenceRule W) (j : ℕ) :
    surcharged W (652306195 + 679477248 * j) < surcharged W (130608550 + 136048896 * j) :=
  row_fails row3_permit row3_fee prices row3_unmarked row3_marked row3_over j

/-- Row 4, Zero cap 26 route 53: parent `10126099+10616832j` at old fee 5, charged gate `14417830+15116544j`. -/
theorem row4_unmarked (j : ℕ) : (10126099 + 10616832 * j) % 2304 ≠ 1702 := by omega

theorem row4_marked (j : ℕ) : (14417830 + 15116544 * j) % 2304 = 1702 := by omega

theorem row4_admissible (j : ℕ) : (14417830 + 15116544 * j) % 9 = 1 := by omega

theorem row4_over (j : ℕ) : 5 * (10126099 + 10616832 * j) < 6 * (14417830 + 15116544 * j) := by omega

theorem row4_physical (j : ℕ) :
    27 * (10126099 + 10616832 * j) = 1 + 256 * (1067987 + 1119744 * j) ∧
    (1067987 + 1119744 * j) % 2 = 1 ∧ (10126099 + 10616832 * j) % 9 = 1 :=
  ⟨by ring, by omega, by omega⟩

theorem row4_permit : referenceRule.permit (10126099, 10616832) = true := by decide

theorem row4_fee : referenceRule.fee (10126099, 10616832) = 5 := by decide

theorem row4_fails {W : ℕ → ℕ} (prices : Prices referenceRule W) (j : ℕ) :
    surcharged W (10126099 + 10616832 * j) < surcharged W (14417830 + 15116544 * j) :=
  row_fails row4_permit row4_fee prices row4_unmarked row4_marked row4_over j

/-- Row 5, One cap 126 route 119: parent `180855334+181398528j` at old fee 4, charged gate `643041190+644972544j`. -/
theorem row5_unmarked (j : ℕ) : (180855334 + 181398528 * j) % 2304 ≠ 1702 := by omega

theorem row5_marked (j : ℕ) : (643041190 + 644972544 * j) % 2304 = 1702 := by omega

theorem row5_admissible (j : ℕ) : (643041190 + 644972544 * j) % 9 = 1 := by omega

theorem row5_over (j : ℕ) : 4 * (180855334 + 181398528 * j) < 6 * (643041190 + 644972544 * j) := by omega

theorem row5_physical (j : ℕ) :
    180855334 + 181398528 * j = 2 * (90427667 + 90699264 * j) ∧
    27 * (90427667 + 90699264 * j) = 1 + 256 * (9537293 + 9565938 * j) ∧
    (9537293 + 9565938 * j) % 2 = 1 ∧ (180855334 + 181398528 * j) % 9 = 1 :=
  ⟨by ring, by ring, by omega, by omega⟩

theorem row5_permit : referenceRule.permit (180855334, 181398528) = true := by decide

theorem row5_fee : referenceRule.fee (180855334, 181398528) = 4 := by decide

theorem row5_fails {W : ℕ → ℕ} (prices : Prices referenceRule W) (j : ℕ) :
    surcharged W (180855334 + 181398528 * j) < surcharged W (643041190 + 644972544 * j) :=
  row_fails row5_permit row5_fee prices row5_unmarked row5_marked row5_over j

/-- Row 6, native Z.atom1: parent `1988371+3981312j` at old fee 9, charged gate `7549606+15116544j`. -/
theorem row6_unmarked (j : ℕ) : (1988371 + 3981312 * j) % 2304 ≠ 1702 := by omega

theorem row6_marked (j : ℕ) : (7549606 + 15116544 * j) % 2304 = 1702 := by omega

theorem row6_admissible (j : ℕ) : (7549606 + 15116544 * j) % 9 = 1 := by omega

theorem row6_over (j : ℕ) : 9 * (1988371 + 3981312 * j) < 6 * (7549606 + 15116544 * j) := by omega

theorem row6_physical (j : ℕ) :
    27 * (1988371 + 3981312 * j) = 1 + 256 * (209711 + 419904 * j) ∧
    (209711 + 419904 * j) % 2 = 1 ∧ (1988371 + 3981312 * j) % 9 = 1 :=
  ⟨by ring, by omega, by omega⟩

theorem row6_permit : referenceRule.permit (1988371, 3981312) = true := by decide

theorem row6_fee : referenceRule.fee (1988371, 3981312) = 9 := by decide

theorem row6_fails {W : ℕ → ℕ} (prices : Prices referenceRule W) (j : ℕ) :
    surcharged W (1988371 + 3981312 * j) < surcharged W (7549606 + 15116544 * j) :=
  row_fails row6_permit row6_fee prices row6_unmarked row6_marked row6_over j

/-! ## The published G/R prefixes -/

/-- `OOHHOOHOOHOOHHHG` on the three cap-5 rows: the gate is the argument of the final `G`. -/
theorem prefixRowOne :
    walk (fun _ => true) (425813779, 679477248) [2,2,1,1,2,2,1,2,2,1,2,2,1,1,1]
      = some (85258918, 136048896) := by rfl

theorem prefixRowTwo :
    walk (fun _ => true) (199321363, 679477248) [2,2,1,1,2,2,1,2,2,1,2,2,1,1,1]
      = some (39909286, 136048896) := by rfl

theorem prefixRowThree :
    walk (fun _ => true) (652306195, 679477248) [2,2,1,1,2,2,1,2,2,1,2,2,1,1,1]
      = some (130608550, 136048896) := by rfl

/-- `OOHHOOHOOHHOHODDIIDG` on cap 26 route 53. -/
theorem prefixRowFour :
    walk (fun _ => true) (10126099, 10616832) [2,2,1,1,2,2,1,2,2,1,1,2,1,2,0,0,3,3,0]
      = some (14417830, 15116544) := by rfl

/-- `HOOHHOOHOOIIDIIDDIIODDDDDDIR` on cap 126 route 119: the gate is the result of the final `R`. -/
theorem prefixRowFive :
    walk (fun _ => true) (180855334, 181398528)
        [1,2,2,1,1,2,2,1,2,2,3,3,0,3,3,0,0,3,3,2,0,0,0,0,0,0,3,5]
      = some (643041190, 644972544) := by rfl

/-- The native row's `IID` lands on its listed gate only from this start form, not from its parent
form `(1988371, 3981312)`, whose intercept is `1 mod 3` and so admits no `I`. -/
theorem nativeStartForm :
    walk (fun _ => true) (8493308, 17006112) [3,3,0] = some (7549606, 15116544) := by rfl

theorem nativeParentAdmitsNoInverse : (1988371 : ℕ) % 3 = 1 := by norm_num

end CollatzConjecture.TriplingEightThirdPhaseChargeFailures

#print axioms CollatzConjecture.TriplingEightThirdPhaseChargeFailures.row_fails
#print axioms CollatzConjecture.TriplingEightThirdPhaseChargeFailures.row1_fails
#print axioms CollatzConjecture.TriplingEightThirdPhaseChargeFailures.row5_fails
#print axioms CollatzConjecture.TriplingEightThirdPhaseChargeFailures.row6_fails
#print axioms CollatzConjecture.TriplingEightThirdPhaseChargeFailures.prefixRowFive
