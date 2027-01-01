import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.Row314SmallerTransfers
import Collatz.Community.Ledger.Row314FloorOrigins
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.Row314StratifiedPrice
import Collatz.Community.Ledger.Row314TwoFamilyPrice
import Collatz.Community.Ledger.Row314FlexiblePrice
import Collatz.Community.Ledger.ThreeRow224Closed
import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314FloorStockOwners

open ThreeLowPairRank (Q)

set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 2048

/-- A live row-314 point in the stated guard classes is live at the old rank
(the third `Open` disjunct). The seed divisibility side condition is the one
used by the landed `donorLive` argument: a seed witness would give
`4^11 ∣ 3*b-278`. -/
private theorem live_affine {b h : ℕ} (hb : b = 82 + 288 * h)
    (hv : ¬2 ^ 6 ∣ 46 + 162 * h) (cv : ¬2 ^ 7 ∣ 56 + 216 * h)
    (seed : ¬4 ^ 11 ∣ 3 * b - 278) : ThreeRow224Price.Live b := by
  refine ⟨Or.inr (Or.inr ⟨h, hb, ?_⟩), Or.inr (by omega)⟩
  rintro (e | e | ⟨g, w, eq, _⟩)
  · exact hv e
  · exact cv e
  · apply seed
    obtain ⟨v, hv⟩ := (Nat.pow_dvd_pow 4 (by omega : 11 ≤ g + 11))
    exact ⟨v * w, by rw [hv, Nat.mul_assoc] at eq; omega⟩

/-- `Floor` at the localized low donors is exactly the `Keep` side condition
in the stratified price. -/
private theorem keep_of_floor {b : ℕ}
    (h : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors b) :
    Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors
      Row314TwoFamilyIndependentFootprints.Donors b := by
  rcases h with hit | ⟨t, eq, foot⟩ | ⟨t, eq, hit⟩
  · exact Row314JointPrice.keep_of_extra (Or.inl hit)
  · exact Or.inr (Or.inl ⟨t, eq, foot⟩)
  · exact Or.inr (Or.inr ⟨t, eq, Or.inr (Or.inl hit)⟩)

/-- At a live Floor donor with the companion-five residue, the actual stock
`Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale` is the
identity: the three pricing layers each reduce (`%4608 ≠ 946`, `%576 ≠ 82`,
then the stratified Floor price `1`). -/
private theorem stock_eq_of_floor {b : ℕ} (live : ThreeRow224Price.Live b) (row : b % 288 = 82)
    (off4608 : b % 4608 ≠ 946) (off576 : b % 576 ≠ 82) (five : b % 2304 = 2098)
    (nr : ¬Row314OwnThreeFourFive.Raised b)
    (keep : Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors
      Row314TwoFamilyIndependentFootprints.Donors b)
    (floor : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors b) :
    Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale b = b := by
  have h1 : Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale b = Row314TwoFamilyPrice.price Row314TwoFamilyIndependentFootprints.CheapSix Row314TwoFamilyIndependentFootprints.Shield Row314LocalizedFootprints.LowDonors Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade b * b := by
    simp only [Row314TwoFamilyIndependentFootprints.weight, Row314TwoFamilyPrice.weight,
      Row314TariffBottom.weight]
    exact ThreeRow314Price.at_open314 live row
  rw [h1, Row314TwoFamilyPrice.off_six Row314OwnOneFullGradeTable.grade off4608,
    Row314FlexiblePrice.at_not_one Row314OwnOneFullGradeTable.grade off576,
    Row314StratifiedPrice.at_floor Row314OwnOneFullGradeTable.grade five nr keep floor,
    one_mul]

/-- At a live row-314 caller the new stock price is a positive multiple of the
caller, hence at least the caller. -/
private theorem le_stock_of_live {b : ℕ} (live : ThreeRow224Price.Live b) (row : b % 288 = 82) :
    b ≤ Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale b := by
  have h1 : Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale b = Row314TwoFamilyPrice.price Row314TwoFamilyIndependentFootprints.CheapSix Row314TwoFamilyIndependentFootprints.Shield Row314LocalizedFootprints.LowDonors Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade b * b := by
    simp only [Row314TwoFamilyIndependentFootprints.weight, Row314TwoFamilyPrice.weight,
      Row314TariffBottom.weight]
    exact ThreeRow314Price.at_open314 live row
  rw [h1]
  exact Nat.le_mul_of_pos_left b
    (Row314TwoFamilyPrice.positive _ _ _ _ Row314OwnOneFullGradeTable.grade b)

/-- Shortcut iterates of one affine form, by the landed
`shortcutIterate_add_pow` translation lemma (the proof of the private
`iterate_value` in `TriplingLowerPositiveAffine`, reproved here). -/
private theorem iterate_affine (aSeed aStride k x : ℕ) (h : 2 ^ k ∣ aStride) :
    shortcutStep^[k] (aSeed + aStride * x) =
      shortcutStep^[k] aSeed + shortcutSlope k aSeed * (aStride / 2 ^ k) * x := by
  obtain ⟨c, hc⟩ := h
  rw [hc, mul_assoc, shortcutIterate_add_pow, Nat.mul_div_cancel_left c (by positivity),
    mul_assoc]

/-- Two affine forms whose seeds meet at the stated clocks with matching
translated slopes meet at those clocks for every parameter. -/
private theorem meets_affine {aSeed aStride bSeed bStride k l : ℕ}
    (hk : 2 ^ k ∣ aStride) (hl : 2 ^ l ∣ bStride)
    (hbase : shortcutStep^[k] aSeed = shortcutStep^[l] bSeed)
    (hslope : shortcutSlope k aSeed * (aStride / 2 ^ k) =
      shortcutSlope l bSeed * (bStride / 2 ^ l)) (z : ℕ) :
    Row314SmallerTransfers.Meets (aSeed + aStride * z) (bSeed + bStride * z) := by
  refine ⟨k, l, ?_⟩
  rw [iterate_affine aSeed aStride k z hk, iterate_affine bSeed bStride l z hl, hbase, hslope]

/-- Owner 1430 (note n-3477a90928): the displayed Floor donor `D` is live, not
Raised, has `1052973630738137088`-slope divisible enough that every residue below is constant,
and meets `B` at clocks (31,4) on both arms; hence the stated `Paid` at the
actual stock for every `z`. -/
theorem paid1430 (z : ℕ) :
    Row314CommonRank.Paid (Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale) (((241131826 + 241864704 * (194589828247 + 1099511627776 * z)) - 82) / 288) := by
  have hB : (241131826 + 241864704 * (194589828247 + 1099511627776 * z)) = (47064411210612625714 + 265933054396600418304 * z) := by ring
  have hidx : ((241131826 + 241864704 * (194589828247 + 1099511627776 * z)) - 82) / 288 = 163418094481293839 + 923378661099307008 * z := by rw [hB]; omega
  have hpar : 82 + 288 * (163418094481293839 + 923378661099307008 * z) = (47064411210612625714 + 265933054396600418304 * z) := by omega
  have liveB : ThreeRow224Price.Live (47064411210612625714 + 265933054396600418304 * z) :=
    live_affine (b := (47064411210612625714 + 265933054396600418304 * z)) (h := 163418094481293839 + 923378661099307008 * z) (by omega) (by omega)
      (by omega) (by omega)
  have liveD : ThreeRow224Price.Live (186353607164168242 + 1052973630738137088 * z) :=
    live_affine (b := (186353607164168242 + 1052973630738137088 * z)) (h := 647061135986695 + 3656158440062976 * z) (by omega) (by omega)
      (by omega) (by omega)
  have floorD : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (186353607164168242 + 1052973630738137088 * z) := by
    have donor : Row314JointInterior.Donors (186353607164168242 + 1052973630738137088 * z) := by
      refine ⟨Row314JointInterior.b41472_22194, Row314JointInterior.PathData.b41472_22194Path,
        Row314JointInterior.b41472_22194[0]'(by decide), List.getElem_mem (by decide), ?_⟩
      show (186353607164168242 + 1052973630738137088 * z) % 301989888 = 463603762 % 301989888
      omega
    exact Or.inl (Or.inr (Or.inl donor))
  have stockD : Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale (186353607164168242 + 1052973630738137088 * z) = (186353607164168242 + 1052973630738137088 * z) :=
    stock_eq_of_floor liveD (by omega) (by omega) (by omega) (by omega)
      (by unfold Row314OwnThreeFourFive.Raised; omega) (keep_of_floor floorD) floorD
  have ltstock : Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale (186353607164168242 + 1052973630738137088 * z) < Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale (47064411210612625714 + 265933054396600418304 * z) :=
    stockD.le.trans_lt ((by omega : (186353607164168242 + 1052973630738137088 * z) < (47064411210612625714 + 265933054396600418304 * z)).trans_le
      (le_stock_of_live liveB (by omega)))
  have meetLo : Row314SmallerTransfers.Meets (47064411210612625714 + 265933054396600418304 * z) (186353607164168242 + 1052973630738137088 * z) :=
    meets_affine (aSeed := 47064411210612625714) (aStride := 265933054396600418304) (bSeed := 186353607164168242) (bStride := 1052973630738137088) (k := 31) (l := 4) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z
  have meetHi : Row314SmallerTransfers.Meets (9 * (47064411210612625714 + 265933054396600418304 * z) - 1) (9 * (186353607164168242 + 1052973630738137088 * z) - 1) := by
    have eB : 9 * (47064411210612625714 + 265933054396600418304 * z) - 1 = 423579700895513631425 + 2393397489569403764736 * z := by omega
    have eD : 9 * (186353607164168242 + 1052973630738137088 * z) - 1 = 1677182464477514177 + 9476762676643233792 * z := by omega
    rw [eB, eD]
    exact meets_affine (aSeed := 423579700895513631425) (aStride := 2393397489569403764736) (bSeed := 1677182464477514177) (bStride := 9476762676643233792) (k := 31) (l := 4) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z
  rw [hidx]
  refine Or.inr (Or.inr (Or.inl ⟨(186353607164168242 + 1052973630738137088 * z), by omega, by omega, ?_, ?_, ?_⟩))
  · show Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale (186353607164168242 + 1052973630738137088 * z) < Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale (82 + 288 * (163418094481293839 + 923378661099307008 * z))
    rw [hpar]; exact ltstock
  · show Row314SmallerTransfers.Meets (82 + 288 * (163418094481293839 + 923378661099307008 * z)) (186353607164168242 + 1052973630738137088 * z)
    rw [hpar]; exact meetLo
  · show Row314SmallerTransfers.Meets (9 * (82 + 288 * (163418094481293839 + 923378661099307008 * z)) - 1) (9 * (186353607164168242 + 1052973630738137088 * z) - 1)
    rw [hpar]; exact meetHi

/-- Owner 2815 (note n-3477a90928): the displayed Floor donor `D` is live, not
Raised, has `2166612408926208`-slope divisible enough that every residue below is constant,
and meets `B` at clocks (28,10) on both arms; hence the stated `Paid` at the
actual stock for every `z`. -/
theorem paid2815 (z : ℕ) :
    Row314CommonRank.Paid (Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale) (((62972722 + 241864704 * (987742119 + 1073741824 * z)) - 82) / 288) := by
  have hB : (62972722 + 241864704 * (987742119 + 1073741824 * z)) = (238899955303240498 + 259700248434180096 * z) := by ring
  have hidx : ((62972722 + 241864704 * (987742119 + 1073741824 * z)) - 82) / 288 = 829513733691807 + 901736973729792 * z := by rw [hB]; omega
  have hpar : 82 + 288 * (829513733691807 + 901736973729792 * z) = (238899955303240498 + 259700248434180096 * z) := by omega
  have liveB : ThreeRow224Price.Live (238899955303240498 + 259700248434180096 * z) :=
    live_affine (b := (238899955303240498 + 259700248434180096 * z)) (h := 829513733691807 + 901736973729792 * z) (by omega) (by omega)
      (by omega) (by omega)
  have liveD : ThreeRow224Price.Live (1993080910675762 + 2166612408926208 * z) :=
    live_affine (b := (1993080910675762 + 2166612408926208 * z)) (h := 6920419828735 + 7522959753216 * z) (by omega) (by omega)
      (by omega) (by omega)
  have floorD : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (1993080910675762 + 2166612408926208 * z) := by
    have cell : Row314FloorOrigins.Cell (24029235516 + 26121388032 * z) := by
      refine ⟨(16384, 2364), by decide, ?_⟩
      show (24029235516 + 26121388032 * z) % 16384 = 2364 % 16384
      omega
    refine (Row314FloorOrigins.floor_iff (1993080910675762 + 2166612408926208 * z)).mpr (Or.inr ⟨(24029235516 + 26121388032 * z), ?_, cell⟩)
    show (1993080910675762 + 2166612408926208 * z) = 82 + 288 * (127 + 288 * (24029235516 + 26121388032 * z))
    omega
  have stockD : Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale (1993080910675762 + 2166612408926208 * z) = (1993080910675762 + 2166612408926208 * z) :=
    stock_eq_of_floor liveD (by omega) (by omega) (by omega) (by omega)
      (by unfold Row314OwnThreeFourFive.Raised; omega) (keep_of_floor floorD) floorD
  have ltstock : Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale (1993080910675762 + 2166612408926208 * z) < Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale (238899955303240498 + 259700248434180096 * z) :=
    stockD.le.trans_lt ((by omega : (1993080910675762 + 2166612408926208 * z) < (238899955303240498 + 259700248434180096 * z)).trans_le
      (le_stock_of_live liveB (by omega)))
  have meetLo : Row314SmallerTransfers.Meets (238899955303240498 + 259700248434180096 * z) (1993080910675762 + 2166612408926208 * z) :=
    meets_affine (aSeed := 238899955303240498) (aStride := 259700248434180096) (bSeed := 1993080910675762) (bStride := 2166612408926208) (k := 28) (l := 10) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z
  have meetHi : Row314SmallerTransfers.Meets (9 * (238899955303240498 + 259700248434180096 * z) - 1) (9 * (1993080910675762 + 2166612408926208 * z) - 1) := by
    have eB : 9 * (238899955303240498 + 259700248434180096 * z) - 1 = 2150099597729164481 + 2337302235907620864 * z := by omega
    have eD : 9 * (1993080910675762 + 2166612408926208 * z) - 1 = 17937728196081857 + 19499511680335872 * z := by omega
    rw [eB, eD]
    exact meets_affine (aSeed := 2150099597729164481) (aStride := 2337302235907620864) (bSeed := 17937728196081857) (bStride := 19499511680335872) (k := 28) (l := 10) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z
  rw [hidx]
  refine Or.inr (Or.inr (Or.inl ⟨(1993080910675762 + 2166612408926208 * z), by omega, by omega, ?_, ?_, ?_⟩))
  · show Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale (1993080910675762 + 2166612408926208 * z) < Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale (82 + 288 * (829513733691807 + 901736973729792 * z))
    rw [hpar]; exact ltstock
  · show Row314SmallerTransfers.Meets (82 + 288 * (829513733691807 + 901736973729792 * z)) (1993080910675762 + 2166612408926208 * z)
    rw [hpar]; exact meetLo
  · show Row314SmallerTransfers.Meets (9 * (82 + 288 * (829513733691807 + 901736973729792 * z)) - 1) (9 * (1993080910675762 + 2166612408926208 * z) - 1)
    rw [hpar]; exact meetHi

/-- Owner 4095 (note n-3477a90928): the displayed Floor donor `D` is live, not
Raised, has `9476762676643233792`-slope divisible enough that every residue below is constant,
and meets `B` at clocks (31,4) on both arms; hence the stated `Paid` at the
actual stock for every `z`. -/
theorem paid4095 (z : ℕ) :
    Row314CommonRank.Paid (Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale) (((94673458 + 241864704 * (324433987741 + 1099511627776 * z)) - 82) / 288) := by
  have hB : (94673458 + 241864704 * (324433987741 + 1099511627776 * z)) = (78469130412611267122 + 265933054396600418304 * z) := by ring
  have hidx : ((94673458 + 241864704 * (324433987741 + 1099511627776 * z)) - 82) / 288 = 272462258377122455 + 923378661099307008 * z := by rw [hB]; omega
  have hpar : 82 + 288 * (272462258377122455 + 923378661099307008 * z) = (78469130412611267122 + 265933054396600418304 * z) := by omega
  have liveB : ThreeRow224Price.Live (78469130412611267122 + 265933054396600418304 * z) :=
    live_affine (b := (78469130412611267122 + 265933054396600418304 * z)) (h := 272462258377122455 + 923378661099307008 * z) (by omega) (by omega)
      (by omega) (by omega)
  have liveD : ThreeRow224Price.Live (2796317772719836978 + 9476762676643233792 * z) :=
    live_affine (b := (2796317772719836978 + 9476762676643233792 * z)) (h := 9709436710832767 + 32905425960566784 * z) (by omega) (by omega)
      (by omega) (by omega)
  have floorD : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (2796317772719836978 + 9476762676643233792 * z) := by
    have donor : Row314JointInterior.Donors (2796317772719836978 + 9476762676643233792 * z) := by
      refine ⟨Row314JointInterior.b41472_37042, Row314JointInterior.PathData.b41472_37042Path,
        Row314JointInterior.b41472_37042[0]'(by decide), List.getElem_mem (by decide), ?_⟩
      show (2796317772719836978 + 9476762676643233792 * z) % 301989888 = 571723570 % 301989888
      omega
    exact Or.inl (Or.inr (Or.inl donor))
  have stockD : Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale (2796317772719836978 + 9476762676643233792 * z) = (2796317772719836978 + 9476762676643233792 * z) :=
    stock_eq_of_floor liveD (by omega) (by omega) (by omega) (by omega)
      (by unfold Row314OwnThreeFourFive.Raised; omega) (keep_of_floor floorD) floorD
  have ltstock : Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale (2796317772719836978 + 9476762676643233792 * z) < Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale (78469130412611267122 + 265933054396600418304 * z) :=
    stockD.le.trans_lt ((by omega : (2796317772719836978 + 9476762676643233792 * z) < (78469130412611267122 + 265933054396600418304 * z)).trans_le
      (le_stock_of_live liveB (by omega)))
  have meetLo : Row314SmallerTransfers.Meets (78469130412611267122 + 265933054396600418304 * z) (2796317772719836978 + 9476762676643233792 * z) :=
    meets_affine (aSeed := 78469130412611267122) (aStride := 265933054396600418304) (bSeed := 2796317772719836978) (bStride := 9476762676643233792) (k := 31) (l := 4) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z
  have meetHi : Row314SmallerTransfers.Meets (9 * (78469130412611267122 + 265933054396600418304 * z) - 1) (9 * (2796317772719836978 + 9476762676643233792 * z) - 1) := by
    have eB : 9 * (78469130412611267122 + 265933054396600418304 * z) - 1 = 706222173713501404097 + 2393397489569403764736 * z := by omega
    have eD : 9 * (2796317772719836978 + 9476762676643233792 * z) - 1 = 25166859954478532801 + 85290864089789104128 * z := by omega
    rw [eB, eD]
    exact meets_affine (aSeed := 706222173713501404097) (aStride := 2393397489569403764736) (bSeed := 25166859954478532801) (bStride := 85290864089789104128) (k := 31) (l := 4) (by decide) (by decide) (by decide +kernel) (by decide +kernel) z
  rw [hidx]
  refine Or.inr (Or.inr (Or.inl ⟨(2796317772719836978 + 9476762676643233792 * z), by omega, by omega, ?_, ?_, ?_⟩))
  · show Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale (2796317772719836978 + 9476762676643233792 * z) < Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale (82 + 288 * (272462258377122455 + 923378661099307008 * z))
    rw [hpar]; exact ltstock
  · show Row314SmallerTransfers.Meets (82 + 288 * (272462258377122455 + 923378661099307008 * z)) (2796317772719836978 + 9476762676643233792 * z)
    rw [hpar]; exact meetLo
  · show Row314SmallerTransfers.Meets (9 * (82 + 288 * (272462258377122455 + 923378661099307008 * z)) - 1) (9 * (2796317772719836978 + 9476762676643233792 * z) - 1)
    rw [hpar]; exact meetHi

/-- Owner 1430: under the actual stock `Below`, the `Paid` above gives the
row-314 agreement `Q` at this caller (the landed
`Row314CommonRank.pay` transport). -/
theorem q1430 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (below : TriplingAgreementBelowWith (Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale) P
      (Row314CommonRank.parent (((241131826 + 241864704 * (194589828247 + 1099511627776 * z)) - 82) / 288))) :
    Q P (Row314CommonRank.parent (((241131826 + 241864704 * (194589828247 + 1099511627776 * z)) - 82) / 288)) :=
  Row314CommonRank.pay inv (paid1430 z) below

/-- Owner 2815: under the actual stock `Below`, the `Paid` above gives the
row-314 agreement `Q` at this caller (the landed
`Row314CommonRank.pay` transport). -/
theorem q2815 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (below : TriplingAgreementBelowWith (Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale) P
      (Row314CommonRank.parent (((62972722 + 241864704 * (987742119 + 1073741824 * z)) - 82) / 288))) :
    Q P (Row314CommonRank.parent (((62972722 + 241864704 * (987742119 + 1073741824 * z)) - 82) / 288)) :=
  Row314CommonRank.pay inv (paid2815 z) below

/-- Owner 4095: under the actual stock `Below`, the `Paid` above gives the
row-314 agreement `Q` at this caller (the landed
`Row314CommonRank.pay` transport). -/
theorem q4095 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (below : TriplingAgreementBelowWith (Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale) P
      (Row314CommonRank.parent (((94673458 + 241864704 * (324433987741 + 1099511627776 * z)) - 82) / 288))) :
    Q P (Row314CommonRank.parent (((94673458 + 241864704 * (324433987741 + 1099511627776 * z)) - 82) / 288)) :=
  Row314CommonRank.pay inv (paid4095 z) below

#print axioms stock_eq_of_floor
#print axioms paid1430
#print axioms paid2815
#print axioms paid4095

end CollatzConjecture.Row314FloorStockOwners
