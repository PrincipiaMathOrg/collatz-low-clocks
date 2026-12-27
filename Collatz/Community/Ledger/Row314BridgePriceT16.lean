import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-!
# Bridge price lemma, t = 16 cylinder with a Shield helper

For `q = 2761 + 32768 u`, the buyer `B = 82 + 576 q` and the helper
`h = 53074 + 629856 u` satisfy `T^16 B = h` and `T^16 (9B-1) = 9h-1`
(`T` = `shortcutStep`), with `h ≡ 82 mod 288` and slope `h/B = 2187/65536`.

Price at `old = Row314CrossedFloorBatchCriterion.weight`: if both are Live,
`h` is in `Row314TwoFamilyIndependentFootprints.Shield`, `B` is not Discounted
(the criterion file's own `Discounted`), and `u` is even, then
`weight h < weight B`.

Scope: `h ≡ 82 mod 576` (the Shield-low fee branch) holds exactly for even `u`;
for odd `u`, `h ≡ 370 mod 576` and its fee comes from the stratified price.
-/

namespace CollatzConjecture.Row314BridgePriceT16
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (Shield)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- the buyer `B = 82 + 576 q`, `q = 2761 + 32768 u` -/
abbrev buyer (u : ℕ) : ℕ := 82 + 576 * (2761 + 32768 * u)

/-- the helper `h = 53074 + 629856 u` -/
abbrev helper (u : ℕ) : ℕ := 53074 + 629856 * u

theorem orbit_affine (u : ℕ) : shortcutStep^[16] (1590418 + 18874368*u) = 53074 + 629856*u := by
  have h0 : shortcutStep (1590418 + 18874368*u) = 795209 + 9437184*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h1 : shortcutStep (795209 + 9437184*u) = 1192814 + 14155776*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h2 : shortcutStep (1192814 + 14155776*u) = 596407 + 7077888*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h3 : shortcutStep (596407 + 7077888*u) = 894611 + 10616832*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h4 : shortcutStep (894611 + 10616832*u) = 1341917 + 15925248*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h5 : shortcutStep (1341917 + 15925248*u) = 2012876 + 23887872*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h6 : shortcutStep (2012876 + 23887872*u) = 1006438 + 11943936*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h7 : shortcutStep (1006438 + 11943936*u) = 503219 + 5971968*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h8 : shortcutStep (503219 + 5971968*u) = 754829 + 8957952*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h9 : shortcutStep (754829 + 8957952*u) = 1132244 + 13436928*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h10 : shortcutStep (1132244 + 13436928*u) = 566122 + 6718464*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h11 : shortcutStep (566122 + 6718464*u) = 283061 + 3359232*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h12 : shortcutStep (283061 + 3359232*u) = 424592 + 5038848*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h13 : shortcutStep (424592 + 5038848*u) = 212296 + 2519424*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h14 : shortcutStep (212296 + 2519424*u) = 106148 + 1259712*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h15 : shortcutStep (106148 + 1259712*u) = 53074 + 629856*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  rw [Function.iterate_succ_apply, h0, Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_zero_apply]

theorem nine_orbit_affine (u : ℕ) : shortcutStep^[16] (14313761 + 169869312*u) = 477665 + 5668704*u := by
  have h0 : shortcutStep (14313761 + 169869312*u) = 21470642 + 254803968*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h1 : shortcutStep (21470642 + 254803968*u) = 10735321 + 127401984*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h2 : shortcutStep (10735321 + 127401984*u) = 16102982 + 191102976*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h3 : shortcutStep (16102982 + 191102976*u) = 8051491 + 95551488*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h4 : shortcutStep (8051491 + 95551488*u) = 12077237 + 143327232*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h5 : shortcutStep (12077237 + 143327232*u) = 18115856 + 214990848*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h6 : shortcutStep (18115856 + 214990848*u) = 9057928 + 107495424*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h7 : shortcutStep (9057928 + 107495424*u) = 4528964 + 53747712*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h8 : shortcutStep (4528964 + 53747712*u) = 2264482 + 26873856*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h9 : shortcutStep (2264482 + 26873856*u) = 1132241 + 13436928*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h10 : shortcutStep (1132241 + 13436928*u) = 1698362 + 20155392*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h11 : shortcutStep (1698362 + 20155392*u) = 849181 + 10077696*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h12 : shortcutStep (849181 + 10077696*u) = 1273772 + 15116544*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h13 : shortcutStep (1273772 + 15116544*u) = 636886 + 7558272*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h14 : shortcutStep (636886 + 7558272*u) = 318443 + 3779136*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have h15 : shortcutStep (318443 + 3779136*u) = 477665 + 5668704*u := by
    simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  rw [Function.iterate_succ_apply, h0, Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_zero_apply]

theorem orbit (u : ℕ) : shortcutStep^[16] (buyer u) = helper u := by
  rw [show buyer u = 1590418 + 18874368*u by unfold buyer; omega, orbit_affine]

theorem nine_orbit (u : ℕ) : shortcutStep^[16] (9 * buyer u - 1) = 9 * helper u - 1 := by
  rw [show 9 * buyer u - 1 = 14313761 + 169869312*u by unfold buyer; omega, nine_orbit_affine]
  unfold helper; omega

theorem helper_row (u : ℕ) (even : u % 2 = 0) : helper u % 576 = 82 := by unfold helper; omega

theorem helper_row288 (u : ℕ) : helper u % 288 = 82 := by unfold helper; omega

theorem helper_one_mod_nine (u : ℕ) : helper u % 9 = 1 := by unfold helper; omega

theorem helper_lt (u : ℕ) : helper u < buyer u := by unfold helper buyer; omega

private theorem fee_buyer_ge (u : ℕ) :
    Row314FootRank.low ≤ Row314TwoFamilyIndependentPointed.fee (buyer u) := by
  classical
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six _ (by unfold buyer; omega)]
  by_cases hit : Shield (buyer u)
  · rw [Row314FlexiblePrice.at_low _ (by unfold buyer; omega) hit]
  · rw [Row314FlexiblePrice.at_grade _ (by unfold buyer; omega) hit]
    exact (Nat.le_mul_of_pos_right Row314FootRank.low (by decide : 0<Row314CompSixRank.scale)).trans
      (Row314FootRank.factor_ge _)

private theorem fee_helper (u : ℕ) (even : u % 2 = 0) (shield : Shield (helper u)) :
    Row314TwoFamilyIndependentPointed.fee (helper u) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six _ (by unfold helper; omega),
    Row314FlexiblePrice.at_low _ (helper_row u even) shield]

/-- Weight of the buyer when it is Live and not Discounted. -/
theorem weight_buyer (u : ℕ) (live : Live (buyer u)) (keep : ¬Discounted (buyer u)) :
    Row314CrossedFloorBatchCriterion.weight (buyer u) =
      Row314CostedPointed.K * (Row314TwoFamilyIndependentPointed.fee (buyer u) * buyer u) := by
  unfold Row314CrossedFloorBatchCriterion.weight Row314CostedPointed.weight
  erw [@Row314OwnTwoLift.subset_at_protected _ (fun _ => Classical.propDecidable _) _ _ _ _ _ keep,
    ThreeRow314Price.at_open314 live (by unfold buyer; omega)]

/-- Upper bound on the helper's weight when it is Live (Discounted or not). -/
theorem weight_helper_le (u : ℕ) (live : Live (helper u)) :
    Row314CrossedFloorBatchCriterion.weight (helper u) ≤
      Row314CostedPointed.K * (Row314TwoFamilyIndependentPointed.fee (helper u) * helper u) := by
  classical
  unfold Row314CrossedFloorBatchCriterion.weight Row314CostedPointed.weight Row314OwnTwoLift.subsetWeight
  rw [ThreeRow314Price.at_open314 live (by unfold helper; omega)]
  unfold Row314OwnTwoLift.subsetFee
  have Kpos : 0 < Row314CostedPointed.K := Nat.succ_pos _
  have fpos := Row314TwoFamilyPrice.positive Row314TwoFamilyIndependentFootprints.CheapSix Shield
    Row314LocalizedFootprints.LowDonors Row314TwoFamilyIndependentFootprints.Donors
    Row314OwnOneFullGradeTable.grade (helper u)
  split
  · rw [Nat.one_mul, ← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos Kpos fpos)
  · exact le_of_eq (Nat.mul_assoc _ _ _)

/-- The t = 16 Bridge price: a Shield helper is strictly cheaper than a
non-Discounted buyer at the criterion's weight (even `u`). -/
theorem price_lt (u : ℕ) (even : u % 2 = 0) (liveB : Live (buyer u)) (liveH : Live (helper u))
    (shield : Shield (helper u)) (keep : ¬Discounted (buyer u)) :
    Row314CrossedFloorBatchCriterion.weight (helper u) <
      Row314CrossedFloorBatchCriterion.weight (buyer u) := by
  have Kpos : 0 < Row314CostedPointed.K := Nat.succ_pos _
  have lowpos : 0 < Row314FootRank.low := by
    have e := fee_helper u even shield
    have p : 0 < Row314TwoFamilyIndependentPointed.fee (helper u) :=
      Row314TwoFamilyPrice.positive _ _ _ _ _ _
    omega
  calc Row314CrossedFloorBatchCriterion.weight (helper u)
      ≤ Row314CostedPointed.K * (Row314FootRank.low * helper u) := by
        rw [← fee_helper u even shield]; exact weight_helper_le u liveH
    _ < Row314CostedPointed.K * (Row314FootRank.low * buyer u) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (helper_lt u) lowpos) Kpos
    _ ≤ Row314CostedPointed.K * (Row314TwoFamilyIndependentPointed.fee (buyer u) * buyer u) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (fee_buyer_ge u))
    _ = Row314CrossedFloorBatchCriterion.weight (buyer u) := (weight_buyer u liveB keep).symm

end CollatzConjecture.Row314BridgePriceT16

#print axioms CollatzConjecture.Row314BridgePriceT16.orbit
#print axioms CollatzConjecture.Row314BridgePriceT16.nine_orbit
#print axioms CollatzConjecture.Row314BridgePriceT16.price_lt
