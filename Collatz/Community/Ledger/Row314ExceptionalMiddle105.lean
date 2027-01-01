/-
Extend the 105 pure ternary cells (21 crossed donor lines x 5 pure ternary
226-buyer Foot gates) from Row314MiddleFootprints (already landed in
Row314ExceptionalBatchTernary) to Row314MiddleRaise.weight, Row314BuyerFootprints,
Row314D7Full, and Row314ShieldFloor.

All 105 cells hold unconditionally on Row314MiddleRaise.weight E L for every
E and L (in particular Row314BuyerFootprints.weight scale and Row314D7Full).
Under Row314ShieldFloor.joint scale, all 105 cells hold conditionally on
Row314Floor127PromotionAudit.Retained t, cell (19, 4) holds unconditionally via
b729_54[16] <- b59049_41366[14], and unretained 127-image donors promote to
highCharge = 2^632.
-/
import Collatz.Community.Ledger.Row314ExceptionalBatchTernary
import Collatz.Community.Ledger.Row314D7Full
import Collatz.Community.Ledger.Row314ShieldFloor

namespace CollatzConjecture.Row314ExceptionalMiddle105
open Row314CommonRank (parent Below Guard Paid)
open Row314BatchCrossedShield (buyer)
open Row314CrossedFamilyPurchases (index)
open Row314ExceptionalBatchFloor (u)
open Row314ExceptionalBatchRefined (Receipt rim)
open Row314ExceptionalBatchTernary (book Covered)
open ThreeHeightSixGateCertificates (Form Gate value upper endpoint)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeRow224Closed (scale)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314Floor127PromotionAudit (caller promoted_iff old_weight previous_floor Retained)
open private checked from Collatz.Community.Ledger.Row314ExceptionalBatchTernary
open private Valid gate source_eq from Collatz.Community.Ledger.Row314ExceptionalBatchRefined
open private affine_contact selectedBook selected_book selected_gate
  from Collatz.Community.Ledger.Row314ExceptionalBatchFloor
open private upper_value mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Every Foot-guarded 127-image donor keeps weight `caller t` under
`Row314MiddleRaise.weight E L` for arbitrary `E` and `L`. -/
theorem middle_raise_donor_weight (E : ℕ → Prop) (L : ℕ) {t : ℕ}
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer t)) :
    Row314MiddleRaise.weight E L (caller t) = caller t := by
  have offE : ¬Row314MiddleRaise.Promoted E (caller t) :=
    fun hit => hit.2.2.2.1 (previous_floor foot)
  have offM : ¬Row314MiddleFootprints.Promoted (caller t) :=
    fun hit => hit.2.2.2.1 (previous_floor foot)
  rw [Row314MiddleRaise.weight_eq offE]
  have old := old_weight foot L
  change Row314MiddleRaise.weight Row314MiddleFootprints.Allowed L (caller t) = caller t at old
  rwa [Row314MiddleRaise.weight_eq offM] at old

/-- Every Height-1 buyer along `u w = 2897 + 2916 * w` has weight at least
`2^30 * buyer (u w)` under `Row314MiddleRaise.weight E L`. -/
theorem middle_raise_buyer_bound (E : ℕ → Prop) (L w : ℕ) :
    2 ^ 30 * buyer (u w) ≤ Row314MiddleRaise.weight E L (buyer (u w)) := by
  have bphase : buyer (u w) % 576 = 82 := by
    change (1069882424722 + 5566277615616 * (2897 + 2916 * w)) % 576 = 82
    omega
  have bnot5 : buyer (u w) % 2304 ≠ 2098 := by omega
  have live : Live (buyer (u w)) := by
    have eq : buyer (u w) = 82 + 576 * (buyer (u w) / 576) := by omega
    rw [eq]
    exact Original54HeightOneRank.live _
  change 2 ^ 30 * buyer (u w) ≤ ThreeRow314Price.weight L (Row314MiddleRaise.price E) _ (buyer (u w))
  rw [ThreeRow314Price.at_open314 live (by omega),
    Row314MiddleRaise.non_five bnot5,
    Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six grade (by omega)]
  apply Nat.mul_le_mul_right
  by_cases held : Shield (buyer (u w))
  · rw [Row314FlexiblePrice.at_low grade bphase held]
    exact le_rfl
  · rw [Row314FlexiblePrice.at_grade grade bphase held]
    change (2 : ℕ) ^ 30 ≤ 2 ^ (96 + 32 * min 15 _)
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- All 105 pure ternary cells satisfy `Original54CrossedRank.Swapped` for
`Row314MiddleRaise.weight E L` (every `E`, every `L`). -/
theorem middle_raise_purchase (E : ℕ → Prop) (L : ℕ) (j : Fin 21) (i : Fin 5) (v : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleRaise.weight E L) (buyer (u (rim (book j i) v))) := by
  let r := book j i
  let t := r.time + r.timeStride * v
  let w := rim r v
  obtain ⟨a, b, c, d, hi, lo, pos, small, rate, dc, ds, footA, footM⟩ := checked j i
  have physical : value r.donor v = caller t := by
    rw [Row314Floor127PromotionAudit.caller_chart]
    change r.donor.constant + r.donor.slope * v = _
    rw [dc, ds]
    unfold t
    ring
  have foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer t) := by
    refine ⟨selectedBook i, selected_book i, gate i, selected_gate 0 i, ?_⟩
    rw [Row314Floor127PromotionAudit.buyer_chart]
    let form : Form := ⟨65170 + 147456 * r.time, 147456 * r.timeStride⟩
    have eq : 65170 + 147456 * t = value form v := by
      unfold t form
      change _ = 65170 + 147456 * r.time + 147456 * r.timeStride * v
      ring
    rw [eq]
    exact mod_val form v _ _ footA footM
  have room : value r.donor v < 2 ^ 30 * buyer (u w) := by
    rw [← source_eq r v]
    change r.donor.constant + r.donor.slope * v < 2 ^ 30 * (r.source.constant + r.source.slope * v)
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right v rate)
  have sb : 0 < r.source.constant := by
    change 0 < 16126576134864274 + 16231265527136256 * r.seed
    omega
  have low := affine_contact c d lo v
  have high := affine_contact a b hi v
  rw [source_eq] at low
  rw [upper_value _ _ sb, source_eq] at high
  rw [upper_value _ _ pos] at low
  have positive : 0 < value r.donor v := Nat.add_pos_left pos _
  have residue : value r.donor v % 9 = 1 := by
    rw [physical, Row314Floor127PromotionAudit.caller_chart]
    omega
  have strict : Row314MiddleRaise.weight E L (value r.donor v) <
      Row314MiddleRaise.weight E L (buyer (u w)) := by
    rw [physical, middle_raise_donor_weight E L foot]
    exact (physical ▸ room).trans_le (middle_raise_buyer_bound E L w)
  exact ⟨_, r.high, r.lowMate, r.low, r.highMate, positive, residue, strict, high, low⟩

/-- Instantiation for `Row314BuyerFootprints.weight L`. -/
theorem buyer_purchase (L : ℕ) (j : Fin 21) (i : Fin 5) (v : ℕ) :
    Original54CrossedRank.Swapped (Row314BuyerFootprints.weight L) (buyer (u (rim (book j i) v))) :=
  middle_raise_purchase (Row314BuyerFootprints.Allowed L) L j i v

/-- Residual obligation for `Row314BuyerFootprints` after removing all 105 pure ternary cells. -/
def BuyerRemaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314TariffBottom.Tight Shield (Row314BuyerFootprints.Kept L) h →
    h % 32768 ≠ 20871 → ¬Row314CompSixCuts.Six h →
    ¬Paid (Row314BuyerFootprints.weight L) h → ¬Checked h → ¬Covered h →
    Below (Row314BuyerFootprints.weight L) P (parent h) → Q P (parent h)

theorem buyer_remaining_iff {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314BuyerFootprints.Remaining L P ↔ BuyerRemaining L P := by
  constructor
  · intro prev h tight ns six unpaid extra _ below
    exact prev h tight ns six unpaid extra below
  · intro rest h tight ns six unpaid extra below
    by_cases hit : Covered h
    · obtain ⟨j, i, v, rfl⟩ := hit
      change Below (Row314BuyerFootprints.weight L) P (parent (index (u (rim (book j i) v)))) at below
      change Q P (parent (index (u (rim (book j i) v))))
      rw [Row314CrossedFamilyPurchases.physical] at below ⊢
      exact Original54CrossedRank.buy inv (buyer_purchase L j i v) below
    · exact rest h tight ns six unpaid extra hit below

theorem buyer_open_steps_iff {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ BuyerRemaining L ReachesOne :=
  (Row314BuyerFootprints.open_steps_iff_remaining big).trans (buyer_remaining_iff invariant)

/-- Residual obligation for `Row314D7Full` after removing all 105 pure ternary cells. -/
def D7Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314BuyerFootprints.Explicit L h →
    ¬Paid (Row314BuyerFootprints.weight L) h →
    ¬Row314TwoDonorCuts.Cut h → ¬Row314BuyerCrossedShield.BoughtE h →
    ¬Row314D22AtCaller.Cut h → ¬Row314D7Full.Cut h → ¬Covered h →
    Row314TariffBottom.Goal (Row314BuyerFootprints.weight L) P h

theorem d7_remaining_iff {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314D7Full.Remaining L P ↔ D7Remaining L P := by
  constructor
  · intro prev h ex unpaid cuts bought d22 d7 _ below
    exact prev h ex unpaid cuts bought d22 d7 below
  · intro rest h ex unpaid cuts bought d22 d7 below
    by_cases hit : Covered h
    · obtain ⟨j, i, v, rfl⟩ := hit
      change Below (Row314BuyerFootprints.weight L) P (parent (index (u (rim (book j i) v)))) at below
      change Q P (parent (index (u (rim (book j i) v))))
      rw [Row314CrossedFamilyPurchases.physical] at below ⊢
      exact Original54CrossedRank.buy inv (buyer_purchase L j i v) below
    · exact rest h ex unpaid cuts bought d22 d7 hit below

theorem d7_open_steps_iff {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ D7Remaining L ReachesOne :=
  (Row314D7Full.open_steps_iff_remaining big).trans (d7_remaining_iff invariant)

/-- Retained 127-image donors keep `joint L (caller t) = caller t` under `Row314ShieldFloor.joint`. -/
theorem shield_floor_donor_weight {L t : ℕ}
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer t)) (ret : Retained t) :
    Row314ShieldFloor.joint L (caller t) = caller t := by
  have off : ¬Row314ShieldFloor.Promoted' Row314MiddleFootprints.Allowed (caller t) := by
    change ¬Row314Floor127PromotionAudit.PromotedPrime (caller t)
    rw [promoted_iff foot]
    exact not_not.mpr ret
  change Row314ShieldFloor.weight' Row314MiddleFootprints.Allowed L (caller t) = caller t
  rw [Row314ShieldFloor.weight_eq off]
  have offM : ¬Row314MiddleFootprints.Promoted (caller t) :=
    fun hit => hit.2.2.2.1 (previous_floor foot)
  have old := old_weight foot L
  change Row314MiddleRaise.weight Row314MiddleFootprints.Allowed L (caller t) = caller t at old
  rwa [Row314MiddleRaise.weight_eq offM] at old

/-- Every `buyer (u w)` keeps `2^30 * buyer (u w) ≤ Row314ShieldFloor.joint L (buyer (u w))`. -/
theorem shield_floor_buyer_bound (L w : ℕ) :
    2 ^ 30 * buyer (u w) ≤ Row314ShieldFloor.joint L (buyer (u w)) := by
  have bnot5 : buyer (u w) % 2304 ≠ 2098 := by
    change (1069882424722 + 5566277615616 * (2897 + 2916 * w)) % 2304 ≠ 2098
    omega
  have offM : ¬Row314MiddleFootprints.Promoted (buyer (u w)) := fun h => bnot5 h.1
  have hmid := middle_raise_buyer_bound Row314MiddleFootprints.Allowed L w
  rw [Row314MiddleRaise.weight_eq offM] at hmid
  exact hmid.trans (Row314ShieldFloor.weight_le Row314MiddleFootprints.Allowed L (buyer (u w)))

/-- Conditional `Row314ShieldFloor.joint` swap for any cell whose 127-image donor is `Retained`. -/
theorem shield_floor_purchase_of_retained (L : ℕ) (j : Fin 21) (i : Fin 5) (v : ℕ)
    (ret : Retained ((book j i).time + (book j i).timeStride * v)) :
    Original54CrossedRank.Swapped (Row314ShieldFloor.joint L) (buyer (u (rim (book j i) v))) := by
  let r := book j i
  let t := r.time + r.timeStride * v
  let w := rim r v
  obtain ⟨a, b, c, d, hi, lo, pos, small, rate, dc, ds, footA, footM⟩ := checked j i
  have physical : value r.donor v = caller t := by
    rw [Row314Floor127PromotionAudit.caller_chart]
    change r.donor.constant + r.donor.slope * v = _
    rw [dc, ds]
    unfold t
    ring
  have foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer t) := by
    refine ⟨selectedBook i, selected_book i, gate i, selected_gate 0 i, ?_⟩
    rw [Row314Floor127PromotionAudit.buyer_chart]
    let form : Form := ⟨65170 + 147456 * r.time, 147456 * r.timeStride⟩
    have eq : 65170 + 147456 * t = value form v := by
      unfold t form
      change _ = 65170 + 147456 * r.time + 147456 * r.timeStride * v
      ring
    rw [eq]
    exact mod_val form v _ _ footA footM
  have room : value r.donor v < 2 ^ 30 * buyer (u w) := by
    rw [← source_eq r v]
    change r.donor.constant + r.donor.slope * v < 2 ^ 30 * (r.source.constant + r.source.slope * v)
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right v rate)
  have sb : 0 < r.source.constant := by
    change 0 < 16126576134864274 + 16231265527136256 * r.seed
    omega
  have low := affine_contact c d lo v
  have high := affine_contact a b hi v
  rw [source_eq] at low
  rw [upper_value _ _ sb, source_eq] at high
  rw [upper_value _ _ pos] at low
  have positive : 0 < value r.donor v := Nat.add_pos_left pos _
  have residue : value r.donor v % 9 = 1 := by
    rw [physical, Row314Floor127PromotionAudit.caller_chart]
    omega
  have strict : Row314ShieldFloor.joint L (value r.donor v) <
      Row314ShieldFloor.joint L (buyer (u w)) := by
    rw [physical, shield_floor_donor_weight foot ret]
    exact (physical ▸ room).trans_le (shield_floor_buyer_bound L w)
  exact ⟨_, r.high, r.lowMate, r.low, r.highMate, positive, residue, strict, high, low⟩

/-- Cell `(19, 4)` (`b729_54[16] <- b59049_41366[14]`) has `Shield (buyer t)` for all `v`. -/
theorem cell19_4_shield (v : ℕ) :
    Shield (Row314Floor127PromotionAudit.buyer ((book 19 4).time + (book 19 4).timeStride * v)) := by
  let t19 := (book 19 4).time + (book 19 4).timeStride * v
  let b := Row314Floor127PromotionAudit.buyer t19
  have b_eq : b = 65170 + 147456 * t19 := Row314Floor127PromotionAudit.buyer_chart t19
  let g729 : Gate := ⟨⟨14031830674, 13060694016⟩, 13, false⟩
  let g59049 : Gate := ⟨⟨129020338, 47775744⟩, 16, true⟩
  let tau := 136641277105142736 + 144115188075855872 * v
  let tau2 := 9607589796455346 + 10133099161583616 * v
  have mem729 : g729 ∈ Row314FootRank.b729_54 := List.mem_iff_getElem.mpr ⟨16, by decide, rfl⟩
  have mem59049 : g59049 ∈ Row314FootRank.b59049_41366 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  have diff : Row314RebookCompSix.seeds Row314FootRank.b729_54 ≠
      Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
  have row : b % 576 = 82 := by
    rw [b_eq]
    change (65170 + 147456 * t19) % 576 = 82
    omega
  have eqb : b = value g729.form tau := by
    rw [b_eq]
    change 65170 + 147456 * (12102796157672360222255 + 12764786611036820078592 * v) =
      14031830674 + 13060694016 * (136641277105142736 + 144115188075855872 * v)
    ring
  have hitb : b % g729.form.slope = g729.form.constant % g729.form.slope := by
    rw [eqb]
    change (14031830674 + 13060694016 * tau) % 13060694016 = 14031830674 % 13060694016
    omega
  have old : Row314RebookedFootprints.Shield b :=
    .seed (Or.inl ⟨row, _, .of729_54, diff, g729, mem729, hitb⟩)
  let src := 3609010 + 3359232 * tau
  have cheapSrc : CheapSix src := by
    refine Or.inr (Or.inl ⟨by change (3609010 + 3359232 * tau) % 4608 = 946; omega,
      734811058 + 272097792 * tau2, ⟨⟨734811058, 272097792⟩, Row314FootRank.b59049_41366,
      .b59049_41366, g59049, mem59049, tau2, rfl, ?_⟩⟩)
    change 3609010 + 3359232 * (136641277105142736 + 144115188075855872 * v) =
      129020338 + 47775744 * (9607589796455346 + 10133099161583616 * v)
    ring
  exact .seed old (Or.inr ⟨src, cheapSrc, ⟨3609010, 3359232⟩, Row314FootRank.b729_54,
    .b729_54, g729, mem729, tau, rfl, eqb⟩)

/-- Cell `(19, 4)` holds unconditionally at `Row314ShieldFloor.joint L`. -/
theorem cell19_4_shield_floor_purchase (L v : ℕ) :
    Original54CrossedRank.Swapped (Row314ShieldFloor.joint L) (buyer (u (rim (book 19 4) v))) :=
  shield_floor_purchase_of_retained L 19 4 v (Or.inl (cell19_4_shield v))

/-- Guarded subset of `Covered` cells that pass `Row314ShieldFloor.joint` directly. -/
def ShieldFloorCovered (h : ℕ) : Prop :=
  ∃ j : Fin 21, ∃ i : Fin 5, ∃ v : ℕ,
    h = index (u (rim (book j i) v)) ∧ Retained ((book j i).time + (book j i).timeStride * v)

theorem cell19_4_in_shield_floor_covered (v : ℕ) :
    ShieldFloorCovered (index (u (rim (book 19 4) v))) :=
  ⟨19, 4, v, rfl, Or.inl (cell19_4_shield v)⟩

/-- Residual obligation for `Row314ShieldFloor` excluding `ShieldFloorCovered` (in particular cell `(19, 4)`). -/
def ShieldFloorRemaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314TariffBottom.Tight Shield Row314ShieldFloor.Kept' h →
    h % 32768 ≠ 20871 → ¬Row314CompSixCuts.Six h →
    ¬Paid (Row314ShieldFloor.joint L) h → ¬Checked h → ¬ShieldFloorCovered h →
    Row314TariffBottom.Goal (Row314ShieldFloor.joint L) P h

theorem shield_floor_remaining_iff {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314TariffBottom.Sparse (Row314ShieldFloor.joint L) Shield Row314ShieldFloor.Kept' Checked P ↔
      ShieldFloorRemaining L P := by
  constructor
  · intro prev h tight ns six unpaid extra _ below
    exact prev h tight ns six unpaid extra below
  · intro rest h tight ns six unpaid extra below
    by_cases hit : ShieldFloorCovered h
    · obtain ⟨j, i, v, rfl, ret⟩ := hit
      change Below (Row314ShieldFloor.joint L) P (parent (index (u (rim (book j i) v)))) at below
      change Q P (parent (index (u (rim (book j i) v))))
      rw [Row314CrossedFamilyPurchases.physical] at below ⊢
      exact Original54CrossedRank.buy inv (shield_floor_purchase_of_retained L j i v ret) below
    · exact rest h tight ns six unpaid extra hit below

theorem shield_floor_open_steps_iff {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ShieldFloorRemaining L ReachesOne :=
  (Row314ShieldFloor.open_steps_iff_remaining' big).trans (shield_floor_remaining_iff invariant)

/-- Any Foot-guarded unretained 127-image caller is promoted to `highCharge = 2^632`
under `Row314ShieldFloor.price' Allowed`. -/
theorem shield_floor_promoted_price_of_unretained {t : ℕ}
    (foot : Row314FootRank.Foot (Row314Floor127PromotionAudit.buyer t)) (unret : ¬Retained t) :
    Row314ShieldFloor.price' Row314MiddleFootprints.Allowed (caller t) = Row314StratifiedPrice.highCharge := by
  have prom : Row314ShieldFloor.Promoted' Row314MiddleFootprints.Allowed (caller t) := by
    change Row314Floor127PromotionAudit.PromotedPrime (caller t)
    exact (promoted_iff foot).mpr unret
  exact Row314ShieldFloor.on prom

#print axioms middle_raise_donor_weight
#print axioms middle_raise_purchase
#print axioms buyer_open_steps_iff
#print axioms d7_open_steps_iff
#print axioms shield_floor_purchase_of_retained
#print axioms cell19_4_shield
#print axioms cell19_4_shield_floor_purchase
#print axioms shield_floor_open_steps_iff
#print axioms shield_floor_promoted_price_of_unretained

end CollatzConjecture.Row314ExceptionalMiddle105
