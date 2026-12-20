import Collatz.Community.Ledger.Row314FloorSourceJointFrontier

namespace CollatzConjecture.Row314RetainedTariffObstruction

open Row314NestedSiblingRule (Mark price)
open Row314CommonRank (parent Guard)
open ThreeRow224Price (Live)
open Row314BatchSiblingCircuits (stock)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A guarded parent is Live (replicating the private `live_of_guard`). -/
theorem live_parent {h : ℕ} (guard : Guard h) : Live (parent h) :=
  ⟨Or.inr (Or.inr ⟨h, rfl, guard⟩), Or.inr (by unfold parent; omega)⟩

/-- Phase `370` mod `576` denies `Mark`: `Mark` requires `OwnOne`, whose
first field is phase `82` mod `576`. -/
theorem not_mark_of_phase370 {extra : ℕ → Prop} {B : ℕ} (h370 : B % 576 = 370) :
    ¬ Mark extra B := by
  rintro ⟨⟨h82, -⟩, -⟩
  omega

/-- At phase `370` the retained tariff applies: the price is `K * stock`. -/
theorem price_eq_retained {extra : ℕ → Prop} {B : ℕ} (h370 : B % 576 = 370) :
    price extra B = K * stock B := by
  classical
  exact Row314CostlyTerminalLift.at_retained (not_mark_of_phase370 h370)

/-- A live phase-`82` (mod `288`) value costs at least itself in stock. -/
theorem le_stock {B : ℕ} (liveB : Live B) (h288 : B % 288 = 82) : B ≤ stock B := by
  have hpos : 0 < fee B :=
    Row314TwoFamilyPrice.positive
      Row314TwoFamilyIndependentFootprints.CheapSix
      Row314TwoFamilyIndependentFootprints.Shield
      Row314LocalizedFootprints.LowDonors
      Row314TwoFamilyIndependentFootprints.Donors
      Row314OwnOneFullGradeTable.grade B
  have hstock : stock B = fee B * B :=
    ThreeRow314Price.at_open314 (L := ThreeRow224Closed.scale) (price := fee)
      (multiplier := Row314TariffBottom.ceiling Row314FootRank.high) liveB h288
  rw [hstock]
  exact Nat.le_mul_of_pos_left B hpos

/-- The retained five-owner price obstruction: at phase `370` mod `576`, a live
owner value `B` can never be bought below a marked caller `C` when
`2^285 * C < K * B`, even at Floor. -/
theorem not_price_lt {extra : ℕ → Prop} {B C : ℕ}
    (h370 : B % 576 = 370) (liveB : Live B)
    (hest : 2^285 * C < K * B) (markC : Mark extra C) :
    ¬ price extra B < price extra C := by
  classical
  have hpriceB : price extra B = K * stock B := price_eq_retained h370
  have hpriceC : price extra C = C := Row314CostlyTerminalLift.at_discount markC
  have h288 : B % 288 = 82 := by omega
  have hstock : B ≤ stock B := le_stock liveB h288
  intro hlt
  rw [hpriceB, hpriceC] at hlt
  have hle1 : K * B ≤ K * stock B := Nat.mul_le_mul le_rfl hstock
  have hle2 : C ≤ 2^285 * C := Nat.le_mul_of_pos_left C (by decide)
  omega

/-- Owner `1430` chart: `B = 241131826 + 241864704u`,
`C = 173419099282 + 173946175488u` (note n-911da2078f). -/
theorem owner1430_not_price_lt {extra : ℕ → Prop}
    (live : ∀ u, ∃ h, Guard h ∧ parent h = 241131826 + 241864704 * u) {u : ℕ}
    (markC : Mark extra (173419099282 + 173946175488 * u)) :
    ¬ price extra (241131826 + 241864704 * u) <
      price extra (173419099282 + 173946175488 * u) := by
  apply not_price_lt (by omega) _ _ markC
  · obtain ⟨h, hg, hph⟩ := live u
    rw [← hph]
    exact live_parent hg
  · have h0 : 2^285 * 173419099282 < K * 241131826 := by decide
    have h1 : 2^285 * 173946175488 < K * 241864704 := by decide
    have h2 : (2^285 * 173946175488) * u ≤ (K * 241864704) * u :=
      Nat.mul_le_mul (le_of_lt h1) le_rfl
    calc 2^285 * (173419099282 + 173946175488 * u)
        = 2^285 * 173419099282 + (2^285 * 173946175488) * u := by ring
      _ < K * 241131826 + (K * 241864704) * u := add_lt_add_of_lt_of_le h0 h2
      _ = K * (241131826 + 241864704 * u) := by ring

/-- Owner `2815` chart: `B = 62972722 + 241864704u`,
`C = 362313774226 + 1391569403904u` (note n-911da2078f). -/
theorem owner2815_not_price_lt {extra : ℕ → Prop}
    (live : ∀ u, ∃ h, Guard h ∧ parent h = 62972722 + 241864704 * u) {u : ℕ}
    (markC : Mark extra (362313774226 + 1391569403904 * u)) :
    ¬ price extra (62972722 + 241864704 * u) <
      price extra (362313774226 + 1391569403904 * u) := by
  apply not_price_lt (by omega) _ _ markC
  · obtain ⟨h, hg, hph⟩ := live u
    rw [← hph]
    exact live_parent hg
  · have h0 : 2^285 * 362313774226 < K * 62972722 := by decide
    have h1 : 2^285 * 1391569403904 < K * 241864704 := by decide
    have h2 : (2^285 * 1391569403904) * u ≤ (K * 241864704) * u :=
      Nat.mul_le_mul (le_of_lt h1) le_rfl
    calc 2^285 * (362313774226 + 1391569403904 * u)
        = 2^285 * 362313774226 + (2^285 * 1391569403904) * u := by ring
      _ < K * 62972722 + (K * 241864704) * u := add_lt_add_of_lt_of_le h0 h2
      _ = K * (62972722 + 241864704 * u) := by ring

/-- Owner `4095` chart: `B = 94673458 + 241864704u`,
`C = 584871541051726066834 + 1494186269970473680896u` (note n-911da2078f). -/
theorem owner4095_not_price_lt {extra : ℕ → Prop}
    (live : ∀ u, ∃ h, Guard h ∧ parent h = 94673458 + 241864704 * u) {u : ℕ}
    (markC : Mark extra (584871541051726066834 + 1494186269970473680896 * u)) :
    ¬ price extra (94673458 + 241864704 * u) <
      price extra (584871541051726066834 + 1494186269970473680896 * u) := by
  apply not_price_lt (by omega) _ _ markC
  · obtain ⟨h, hg, hph⟩ := live u
    rw [← hph]
    exact live_parent hg
  · have h0 : 2^285 * 584871541051726066834 < K * 94673458 := by decide
    have h1 : 2^285 * 1494186269970473680896 < K * 241864704 := by decide
    have h2 : (2^285 * 1494186269970473680896) * u ≤ (K * 241864704) * u :=
      Nat.mul_le_mul (le_of_lt h1) le_rfl
    calc 2^285 * (584871541051726066834 + 1494186269970473680896 * u)
        = 2^285 * 584871541051726066834 + (2^285 * 1494186269970473680896) * u := by ring
      _ < K * 94673458 + (K * 241864704) * u := add_lt_add_of_lt_of_le h0 h2
      _ = K * (94673458 + 241864704 * u) := by ring

#print axioms not_price_lt

end CollatzConjecture.Row314RetainedTariffObstruction
