import Collatz.Community.Ledger.Row314MiddleFootprints

/-!
# Price one at the Middle rank forces a companion-five Floor helper

At `Row314MiddleFootprints.weight L` a row-314 helper `c` that is `Live` and `c % 288 = 82`
has weight `Row314MiddleRaise.price Allowed c * c`. This file shows that price one is only
possible on the companion-five Floor:

* `five_of_live`: a `Live` row-314 number outside the own-one class (`% 576 = 82`), outside
  the six class (`% 4608 = 946`) and not `Raised` is companion five (`% 2304 = 2098`).
  The other residues of the class `370 mod 576` are `3250 mod 4608` and `7282 mod 9216`,
  where `128 ∣ 56+216h`, resp. `64 ∣ 46+162h`, so `ThreeLowPairRank.Open` fails.
* `price_one`: for every `E`, `Row314MiddleRaise.price E c = 1` with `Live c` and
  `c % 288 = 82` gives `c % 2304 = 2098`, `¬ Raised c` and
  `Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors c`.

So a price-one helper for `Row314CommonRank.Paid (Row314MiddleFootprints.weight L)` (third
disjunct) must be a companion-five Floor number: a Localized `LowDonors` member, a 127-ray
number with a Foot 226 source, or an Image number. Barrier for the Floor127 class-1 callers
(think-ea0e342b26fc): their two-arm helpers in the ordinary residues are not Live.
-/

namespace CollatzConjecture.Row314MiddlePriceOneFive
open ThreeRow224Price (Live)
open Row314LocalizedFootprints (LowDonors)

set_option exponentiation.threshold 2048
set_option maxRecDepth 10000
set_option linter.deprecated false

/-- Residue barrier: the ordinary residues of the class `370 mod 576` are not `Live`. -/
theorem five_of_live {b : ℕ} (live : Live b) (row : b % 288 = 82) (notOne : b % 576 ≠ 82)
    (notSix : b % 4608 ≠ 946) (nr : ¬ Row314OwnThreeFourFive.Raised b) : b % 2304 = 2098 := by
  obtain ⟨op, -⟩ := live
  unfold Row314OwnThreeFourFive.Raised at nr
  rcases op with ⟨k, rfl, -⟩ | ⟨i, rfl, -⟩ | ⟨h, rfl, hn⟩
  · omega
  · omega
  · by_contra five
    apply hn
    have cases : (82 + 288 * h) % 9216 = 7282 ∨ (82 + 288 * h) % 4608 = 3250 := by omega
    rcases cases with e | e
    · left
      show 64 ∣ 46 + 162 * h
      omega
    · right; left
      show 128 ∣ 56 + 216 * h
      omega

private theorem pow_ne_one {n : ℕ} (hn : 0 < n) : (2:ℕ) ^ n ≠ 1 := by
  intro e
  have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hn)
  omega

private theorem mul_pow_ne_one {n m : ℕ} (hn : 0 < n) : (2:ℕ) ^ n * m ≠ 1 := by
  intro e
  exact pow_ne_one hn (Nat.eq_one_of_mul_eq_one_right e)

/-- Price one at the Middle rank: only companion-five Floor numbers. -/
theorem price_one {E : ℕ → Prop} {b : ℕ} (live : Live b) (row : b % 288 = 82)
    (one : Row314MiddleRaise.price E b = 1) :
    b % 2304 = 2098 ∧ ¬ Row314OwnThreeFourFive.Raised b ∧
      Row314StratifiedPrice.Floor LowDonors b := by
  classical
  by_cases promoted : Row314MiddleRaise.Promoted E b
  · rw [Row314MiddleRaise.on promoted] at one
    simp only [Row314StratifiedPrice.highCharge, Row314JointPrice.highCharge, Row314JointPrice.baseCharge] at one
    exact absurd one (mul_pow_ne_one (n := 600) (by decide))
  rw [Row314MiddleRaise.off promoted] at one
  unfold Row314MiddleRaise.old Row314TwoFamilyPrice.price at one
  by_cases six : b % 4608 = 946 ∧ ¬ Row314TwoFamilyIndependentFootprints.CheapSix b
  · rw [if_pos six] at one
    simp only [Row314StratifiedPrice.baseCharge, Row314JointPrice.baseCharge] at one
    exact absurd one (pow_ne_one (n := 600) (by decide))
  rw [if_neg six] at one
  unfold Row314FlexiblePrice.price at one
  by_cases own : b % 576 = 82
  · rw [if_pos own] at one
    split_ifs at one
    · simp only [Row314FootRank.low] at one
      exact absurd one (pow_ne_one (n := 30) (by decide))
    · unfold Row314FootRank.factor at one
      exact absurd one (pow_ne_one (by omega))
  rw [if_neg own] at one
  unfold Row314StratifiedPrice.price at one
  by_cases tag : b % 2304 = 2098 ∧ ¬ Row314OwnThreeFourFive.Raised b
  · rw [if_pos tag] at one
    refine ⟨tag.1, tag.2, ?_⟩
    by_cases keep : Row314StratifiedPrice.Keep LowDonors Row314TwoFamilyIndependentFootprints.Donors b
    · by_cases floor : Row314StratifiedPrice.Floor LowDonors b
      · exact floor
      · exfalso
        rw [if_neg (not_not_intro keep), if_neg floor] at one
        by_cases mid : Row314StratifiedPrice.Middle b
        · rw [if_pos mid] at one
          exact pow_ne_one (n := 65) (by decide) one
        · rw [if_neg mid] at one
          exact pow_ne_one (n := 94) (by decide) one
    · exfalso
      rw [if_pos keep] at one
      exact mul_pow_ne_one (n := 600) (by decide) one
  rw [if_neg tag] at one
  unfold Row314FootRank.price at one
  exfalso
  by_cases raised : Row314OwnThreeFourFive.Raised b
  · rw [if_pos raised] at one
    exact mul_pow_ne_one (n := 640) (by decide) one
  rw [if_neg raised] at one
  by_cases sixr : b % 4608 = 946
  · rw [if_pos sixr] at one
    exact mul_pow_ne_one (n := 30) (by decide) one
  exact tag ⟨five_of_live live row own sixr raised, raised⟩

end CollatzConjecture.Row314MiddlePriceOneFive
