import Collatz.Community.Ledger.Row314ShieldFloorCuts
import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.Original54CrossedRank
import Collatz.Community.Ledger.Original54HeightOneRank
import Collatz.Community.Ledger.Row314JointInteriorCore

/-!
# A fee-one Interior-donor helper pays an own-one caller at `Row314ShieldFloor.joint L`

`paid_of_donor_helper`: an own-one caller progression `C = C0 + Cm*u` (`C ≡ 82 mod 576`) with a
companion-five helper progression `d = d0 + dm*u` that lies on a `Row314JointInterior` gate
(hence in `LowDonors`, fee `1`), is not `Raised`, satisfies `d < 2^30 C`, and has straight
contacts `T^i C = T^j d`, `T^x (9C-1) = T^y (9d-1)`, gives `Row314CommonRank.Paid (joint L) h`
at `h = (C-82)/288`. The caller's joint fee is at least `2^30` (own-one: `low` or a grade factor).

`paid266`: the instance on `h = 57530560713236 + 71328803586048*u` with donor
`Row314JointInterior.b41472_12772[0]` and clocks `5/42`, `31/68`.
-/

namespace CollatzConjecture.Row314InteriorDonorHelper
open ThreeHeightSixGateCertificates (value)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314ShieldFloor (joint)
open Row314MiddleFootprints (Allowed)
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- Joint price of a nonraised companion-five parent in `LowDonors`: `1`. -/
theorem donor_fee {y : ℕ} (five : y % 2304 = 2098) (nr : ¬Row314OwnThreeFourFive.Raised y)
    (low : LowDonors y) : Row314ShieldFloor.price' Allowed y = 1 := by
  rw [Row314ShieldFloor.at_floor (Or.inl low), Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_not_one grade (by omega)]
  exact Row314StratifiedPrice.of_A grade five nr low

/-- Joint price of an own-one parent: at least `2^30`. -/
theorem own_fee {c : ℕ} (one : c % 576 = 82) : 2^30 ≤ Row314ShieldFloor.price' Allowed c := by
  classical
  rw [Row314ShieldFloor.non_five (by omega), Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six grade (by omega)]
  by_cases hit : Row314TwoFamilyIndependentFootprints.Shield c
  · rw [Row314FlexiblePrice.at_low grade one hit]; exact le_rfl
  · rw [Row314FlexiblePrice.at_grade grade one hit]
    exact (Nat.le_mul_of_pos_right Row314FootRank.low (by decide : 0 < Row314CompSixRank.scale)).trans
      (Row314FootRank.factor_ge _)

theorem paid_of_donor_helper (L : ℕ) {C0 Cm d0 dm i j x y : ℕ}
    (one : C0 % 576 = 82) (oneM : Cm % 576 = 0)
    (five : d0 % 2304 = 2098) (fiveM : dm % 2304 = 0)
    (nr0 : d0 % 9437184 ≠ 6010930) (nrM : dm % 9437184 = 0)
    (unit : d0 % 9 = 1) (unitM : dm % 9 = 0)
    (size : d0 < 2^30 * C0) (sizeM : dm ≤ 2^30 * Cm)
    (up : ∀ u, shortcutStep^[i] (C0 + Cm*u) = shortcutStep^[j] (d0 + dm*u))
    (low : ∀ u, shortcutStep^[x] (9*(C0+Cm*u)-1) = shortcutStep^[y] (9*(d0+dm*u)-1))
    (don : ∀ u, Row314JointInterior.Donors (d0 + dm*u)) (u : ℕ) :
    Row314CommonRank.Paid (joint L) ((C0 + Cm*u - 82)/288) := by
  have par : Row314CommonRank.parent ((C0 + Cm*u - 82)/288) = C0 + Cm*u := by
    show 82 + 288*((C0 + Cm*u - 82)/288) = _
    have : (C0 + Cm*u) % 288 = 82 := by
      have h1 : C0 % 288 = 82 := by omega
      have h2 : Cm % 288 = 0 := by omega
      rw [Nat.add_mod, Nat.mul_mod, h1, h2]; simp
    omega
  have c1 : (C0 + Cm*u) % 576 = 82 := by
    rw [Nat.add_mod, Nat.mul_mod, one, oneM]; simp
  have f1 : (d0 + dm*u) % 2304 = 2098 := by
    rw [Nat.add_mod, Nat.mul_mod, five, fiveM]; simp
  have r1 : (d0 + dm*u) % 9437184 ≠ 6010930 := by
    rw [Nat.add_mod, Nat.mul_mod, nrM]; simpa [Nat.mod_mod] using nr0
  have u1 : (d0 + dm*u) % 9 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, unit, unitM]; simp
  have nr : ¬Row314OwnThreeFourFive.Raised (d0 + dm*u) := by
    unfold Row314OwnThreeFourFive.Raised; omega
  have lowD : LowDonors (d0 + dm*u) := Or.inr (Or.inl (don u))
  have liveC : ThreeRow224Price.Live (C0 + Cm*u) := by
    rw [show C0 + Cm*u = 82 + 576*((C0 + Cm*u)/576) by omega]; exact Original54HeightOneRank.live _
  have liveD : ThreeRow224Price.Live (d0 + dm*u) := by
    rw [show d0 + dm*u = 2098 + 2304*((d0 + dm*u)/2304) by omega]; exact Original54CrossedRank.h2live _
  have sz : d0 + dm*u < 2^30 * (C0 + Cm*u) := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le size (Nat.mul_le_mul_right u sizeM)
  refine Or.inr (Or.inr (Or.inl ⟨d0 + dm*u, by omega, u1, ?_, ?_, ?_⟩))
  · rw [par]
    rw [show joint L (d0 + dm*u) = Row314ShieldFloor.price' Allowed (d0 + dm*u) * (d0 + dm*u) from
        ThreeRow314Price.at_open314 liveD (by omega),
      show joint L (C0 + Cm*u) = Row314ShieldFloor.price' Allowed (C0 + Cm*u) * (C0 + Cm*u) from
        ThreeRow314Price.at_open314 liveC (by omega),
      donor_fee f1 nr lowD, Nat.one_mul]
    exact sz.trans_le (Nat.mul_le_mul_right _ (own_fee c1))
  · rw [par]; exact ⟨i, j, up u⟩
  · rw [par]; exact ⟨x, y, low u⟩

/-! ## The instance on the 266 cylinder -/

private theorem pairUp :
    pair 5 42 16568801485412050 4284951173207094497842
      20542695432781824 5312662293228350865408 := by decide +kernel

private theorem pairLow :
    pair 31 68 (9 * 16568801485412050 - 1) (9 * 4284951173207094497842 - 1)
      (9 * 20542695432781824) (9 * 5312662293228350865408) := by decide +kernel

private theorem gate_mem :
    (Row314JointInterior.b41472_12772[0]'(by decide)) ∈ Row314JointInterior.b41472_12772 :=
  List.getElem_mem _
private theorem gate_form :
    (Row314JointInterior.b41472_12772[0]'(by decide)).gate.form.slope = 1207959552 ∧
    (Row314JointInterior.b41472_12772[0]'(by decide)).gate.form.constant = 1579979314 := by
  decide +kernel

theorem paid266 (L u : ℕ) :
    Row314CommonRank.Paid (joint L) (57530560713236 + 71328803586048*u) := by
  have key := paid_of_donor_helper L (C0 := 16568801485412050) (Cm := 20542695432781824)
    (d0 := 4284951173207094497842) (dm := 5312662293228350865408) (i := 5) (j := 42) (x := 31) (y := 68)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u => lift pairUp u)
    (fun u => by
      have lin (a c : ℕ) (non : 0 < a) : 9 * (a + c * u) - 1 = (9 * a - 1) + (9 * c) * u := by
        rw [Nat.mul_add, ← Nat.mul_assoc]; omega
      rw [lin 16568801485412050 20542695432781824 (by norm_num),
        lin 4284951173207094497842 5312662293228350865408 (by norm_num)]
      exact lift pairLow u)
    (fun u => ⟨_, .b41472_12772Path, _, gate_mem, by rw [gate_form.1, gate_form.2]; omega⟩) u
  rwa [show (16568801485412050 + 20542695432781824*u - 82)/288 = 57530560713236 + 71328803586048*u by
    omega] at key

#print axioms paid_of_donor_helper
#print axioms paid266
end CollatzConjecture.Row314InteriorDonorHelper
