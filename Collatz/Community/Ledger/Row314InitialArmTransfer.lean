import Collatz.Community.Ledger.Row314ArmCofactorTernary
import Collatz.Community.Ledger.Row314PaidCrossed
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314CostlyTerminalLift
import Collatz.Community.Ledger.Row314RepriceLower
import Collatz.Community.Ledger.Row314FlexiblePrice

/-!
# Row314 initial-arm transfer: original fee descent and rank transfer for the seven charts

Contacts are the landed `Row314InitialArmCrossing.direct_ray_five_chart_*`
(`Row314ArmCofactorTernary.lean`): for each chart, with `c = c0 + dc*w` and
`B = B0 + dB*w`, `T^L (9c-1) = B` and `T^(L+j) c = T^j (9B-1)` for every `w`.

Fee chain at the original weight
`Row314PrepaidFrontier.old = Row314CrossedFloorBatchCriterion.weight`:
every chart donor lies on `DirectImages.ray5`, hence in the Shield set, so
`stock c = 2^30 * c`; every buyer has `stock B ≥ 2^30 * B` since its fee is at
least `low = 2^30`. Hence `old c ≤ K * stock c < K * 2^30 * B ≤ old B` once
`B` is not `Discounted` (`K = Row314CostedPointed.K`), giving
`Crossed old ((B-82)/288)`. `pay_crossed` at `old` plus
`Row314PrepaidRank.step_iff` and `Row314CertifiedBudgetRank.step_iff` transfer
`Below → Q` to `Row314ResidualBuyerRank.rank` unconditionally. A crossed
licence also contradicts `Source.crossed`, so these callers are not residual
Source callers.

The remaining explicit hypothesis per chart is `¬Discounted B` over the
24,307-chart primitive terminal atlas (gcd exclusion, `gcd_excl` below).
Both row-314 callbacks and ChartAsk remain open.
-/

namespace CollatzConjecture.Row314InitialArmTransfer

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314CommonRank (parent Below)
open private stock Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private guard_one live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- Gcd exclusion for the atlas replay: if the residues modulo `gcd dB q`
differ at the base point, the progression `B0 + dB*w` never meets the
residue class of `x` modulo `q`. -/
theorem gcd_excl {B0 dB x q w : ℕ} (h : B0 % Nat.gcd dB q ≠ x % Nat.gcd dB q) :
    (B0 + dB * w) % q ≠ x % q := by
  intro hm
  apply h
  have hgq : Nat.gcd dB q ∣ q := Nat.gcd_dvd_right _ _
  have hgd : Nat.gcd dB q ∣ dB * w :=
    Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) _
  have e1 : (B0 + dB * w) % Nat.gcd dB q = B0 % Nat.gcd dB q := by
    rw [Nat.add_mod, (Nat.dvd_iff_mod_eq_zero).mp hgd, add_zero, Nat.mod_mod]
  have e2 : (B0 + dB * w) % Nat.gcd dB q = x % Nat.gcd dB q := by
    rw [← Nat.mod_mod_of_dvd _ hgq, hm, Nat.mod_mod_of_dvd _ hgq]
  rw [e1] at e2
  exact e2

/-- Every height-one-phase point at or above 82 is Live: it is the parent of
an even guarded caller. -/
theorem live_of_576 {x : ℕ} (h576 : x % 576 = 82) (hge : 82 ≤ x) : Live x := by
  have e : x = parent (2 * (x / 576)) := by unfold parent; omega
  rw [e]
  exact live_of_guard (guard_one _)

/-- At a live row-314 point the stock is the pointed fee times the point. -/
theorem stock_eq_fee {x : ℕ} (live : Live x) (h288 : x % 288 = 82) :
    stock x = Row314TwoFamilyIndependentPointed.fee x * x :=
  ThreeRow314Price.at_open314 live h288

/-- A Shield point in height-one phase pays exactly `low`. -/
theorem fee_shield {x : ℕ} (h576 : x % 576 = 82)
    (shield : Row314TwoFamilyIndependentFootprints.Shield x) :
    Row314TwoFamilyIndependentPointed.fee x = Row314FootRank.low := by
  show Row314TwoFamilyPrice.price _ _ _ _ _ x = _
  rw [Row314TwoFamilyPrice.off_six _ (by omega),
    Row314FlexiblePrice.at_low _ h576 shield]

/-- Every height-one-phase point pays at least `low`. -/
theorem low_le_fee {x : ℕ} (h576 : x % 576 = 82) :
    Row314FootRank.low ≤ Row314TwoFamilyIndependentPointed.fee x := by
  show Row314FootRank.low ≤ Row314TwoFamilyPrice.price _ _ _ _ _ x
  rw [Row314TwoFamilyPrice.off_six _ (by omega)]
  by_cases hit : Row314TwoFamilyIndependentFootprints.Shield x
  · rw [Row314FlexiblePrice.at_low _ h576 hit]
  · rw [Row314FlexiblePrice.at_grade _ h576 hit]
    exact (Nat.le_mul_of_pos_right _ (by decide : 0 < Row314CompSixRank.scale)).trans
      (Row314FootRank.factor_ge _)

theorem low_eq : Row314FootRank.low = 2 ^ 30 := rfl

/-- Shield donors pay `2^30` times their value in stock. -/
theorem stock_shield {x : ℕ} (live : Live x) (h288 : x % 288 = 82) (h576 : x % 576 = 82)
    (shield : Row314TwoFamilyIndependentFootprints.Shield x) :
    stock x = 2 ^ 30 * x := by
  rw [stock_eq_fee live h288, fee_shield h576 shield, low_eq]

/-- Every live height-one-phase buyer has stock at least `2^30` times its value. -/
theorem stock_ge {x : ℕ} (live : Live x) (h288 : x % 288 = 82) (h576 : x % 576 = 82) :
    2 ^ 30 * x ≤ stock x := by
  rw [stock_eq_fee live h288, ← low_eq]
  exact Nat.mul_le_mul (low_le_fee h576) le_rfl

/-- An undiscounted point keeps the full `K`-multiple of its stock at `old`. -/
theorem old_of_not_disc {x : ℕ} (h : ¬Discounted x) :
    Row314PrepaidFrontier.old x = Row314CostedPointed.K * stock x := by
  classical
  exact Row314CostlyTerminalLift.at_retained h

/-- Original fee descent: a donor with stock at most `2^30 * c` is strictly
cheaper at `old` than an undiscounted buyer with stock at least `2^30 * B`. -/
theorem old_lt {c B : ℕ} (hcb : c < B) (hDiscB : ¬Discounted B)
    (hstockC : stock c ≤ 2 ^ 30 * c) (hstockB : 2 ^ 30 * B ≤ stock B)
    (hc_le : c ≤ stock c) :
    Row314PrepaidFrontier.old c < Row314PrepaidFrontier.old B := by
  classical
  have hK : 0 < Row314CostedPointed.K := by
    show 0 < Row314CompFiveSelector.cap + 1
    omega
  have hB : Row314PrepaidFrontier.old B = Row314CostedPointed.K * stock B :=
    old_of_not_disc hDiscB
  have hC : Row314PrepaidFrontier.old c ≤ Row314CostedPointed.K * stock c := by
    by_cases h : Discounted c
    · have e : Row314PrepaidFrontier.old c = c :=
        Row314CostlyTerminalLift.at_discount h
      rw [e]
      exact hc_le.trans (Nat.le_mul_of_pos_left _ hK)
    · rw [old_of_not_disc h]
  calc Row314PrepaidFrontier.old c ≤ Row314CostedPointed.K * stock c := hC
    _ ≤ Row314CostedPointed.K * (2 ^ 30 * c) := Nat.mul_le_mul le_rfl hstockC
    _ < Row314CostedPointed.K * (2 ^ 30 * B) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hcb (by norm_num)) hK
    _ ≤ Row314CostedPointed.K * stock B := Nat.mul_le_mul le_rfl hstockB
    _ = Row314PrepaidFrontier.old B := hB.symm

/-- Two physical contacts plus a strict original price give the crossed
licence at `old`. -/
theorem crossed_old_of {c B L j : ℕ} (cp : 0 < c) (cu : c % 9 = 1)
    (hpar : parent ((B - 82) / 288) = B)
    (h1 : shortcutStep^[L] (9 * c - 1) = B)
    (h2 : shortcutStep^[L + j] c = shortcutStep^[j] (9 * B - 1))
    (hprice : Row314PrepaidFrontier.old c < Row314PrepaidFrontier.old B) :
    Row314PaidCrossed.Crossed Row314PrepaidFrontier.old ((B - 82) / 288) := by
  refine ⟨c, cp, cu, ?_, ?_, ?_⟩
  · rwa [hpar]
  · rw [hpar]
    exact ⟨0, L, by simp [h1]⟩
  · rw [hpar]
    exact ⟨j, L + j, by simp [h2]⟩

/-- A crossed licence at `old` pays the buyer comparison from `Below` at `old`. -/
theorem pay_old_of_crossed {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (hpar : parent ((B - 82) / 288) = B)
    (hcr : Row314PaidCrossed.Crossed Row314PrepaidFrontier.old ((B - 82) / 288))
    (below : Below Row314PrepaidFrontier.old P B) : Q P B := by
  have below' : Below Row314PrepaidFrontier.old P (parent ((B - 82) / 288)) := by
    rwa [hpar]
  have h := Row314PaidCrossed.pay_crossed inv hcr below'
  rwa [hpar] at h

/-- The crossed licence transfers through the prepaid and certified-budget
passes: `Below` at `Row314ResidualBuyerRank.rank` pays the buyer. -/
theorem pay_rank_of_crossed_old {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (hpar : parent ((B - 82) / 288) = B)
    (hcr : Row314PaidCrossed.Crossed Row314PrepaidFrontier.old ((B - 82) / 288))
    (below : Below Row314ResidualBuyerRank.rank P B) : Q P B := by
  have hOld : Below Row314PrepaidFrontier.old P B → Q P B :=
    fun bel => pay_old_of_crossed inv hpar hcr bel
  have hPrev : Below Row314ExternalBudget.previous P B → Q P B :=
    (Row314PrepaidRank.step_iff inv B).mp hOld
  exact (Row314CertifiedBudgetRank.step_iff inv B).mp hPrev below

/-- A crossed licence at `old` contradicts the residual Source structure. -/
theorem not_source_of_crossed_old {h : ℕ}
    (hcr : Row314PaidCrossed.Crossed Row314PrepaidFrontier.old h) :
    ¬ Row314ResidualBuyerRank.Source h :=
  fun src => src.crossed (Or.inr hcr)

/-- Points of the canonical ray 5 lie in the Shield set. -/
theorem shield_ray5 {x t : ℕ} (e : x = 5144340754 + 2579890176 * t) :
    Row314TwoFamilyIndependentFootprints.Shield x := by
  rw [e]
  exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray5 t)


theorem crossed_old_chart_16 (w : ℕ) (hDisc : ¬Discounted (317627589394 + 2484276475105963879170048 * w)) :
    Row314PaidCrossed.Crossed Row314PrepaidFrontier.old (((317627589394 + 2484276475105963879170048 * w) - 82) / 288) := by
  obtain ⟨h1, h2⟩ := Row314InitialArmCrossing.direct_ray_five_chart_16 w
  have hpar : parent (((317627589394 + 2484276475105963879170048 * w) - 82) / 288) = 317627589394 + 2484276475105963879170048 * w := by unfold parent; omega
  have hshield : Row314TwoFamilyIndependentFootprints.Shield (46422583570 + 363087263602825104457728 * w) :=
    shield_ray5 (t := 16 + 140737488355328 * w) (by ring)
  have hstockC : stock (46422583570 + 363087263602825104457728 * w) = 2 ^ 30 * (46422583570 + 363087263602825104457728 * w) :=
    stock_shield (live_of_576 (by omega) (by omega)) (by omega) (by omega) hshield
  have hstockB : 2 ^ 30 * (317627589394 + 2484276475105963879170048 * w) ≤ stock (317627589394 + 2484276475105963879170048 * w) :=
    stock_ge (live_of_576 (by omega) (by omega)) (by omega) (by omega)
  refine crossed_old_of (c := (46422583570 + 363087263602825104457728 * w)) (B := (317627589394 + 2484276475105963879170048 * w)) (L := 21) (j := 43)
    (by omega) (by omega) hpar h1 h2 ?_
  refine old_lt (by omega) hDisc (le_of_eq hstockC) hstockB ?_
  rw [hstockC]
  exact Nat.le_mul_of_pos_left _ (by norm_num)

theorem pay_old_chart_16 (w : ℕ) (hDisc : ¬Discounted (317627589394 + 2484276475105963879170048 * w))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314PrepaidFrontier.old P (317627589394 + 2484276475105963879170048 * w)) : Q P (317627589394 + 2484276475105963879170048 * w) :=
  pay_old_of_crossed inv (by unfold parent; omega) (crossed_old_chart_16 w hDisc) below

theorem pay_rank_chart_16 (w : ℕ) (hDisc : ¬Discounted (317627589394 + 2484276475105963879170048 * w))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314ResidualBuyerRank.rank P (317627589394 + 2484276475105963879170048 * w)) : Q P (317627589394 + 2484276475105963879170048 * w) :=
  pay_rank_of_crossed_old inv (by unfold parent; omega) (crossed_old_chart_16 w hDisc) below

theorem crossed_old_chart_1985 (w : ℕ) (hDisc : ¬Discounted (23382741615058 + 1617367496813778567168 * w)) :
    Row314PaidCrossed.Crossed Row314PrepaidFrontier.old (((23382741615058 + 1617367496813778567168 * w) - 82) / 288) := by
  obtain ⟨h1, h2⟩ := Row314InitialArmCrossing.direct_ray_five_chart_1985 w
  have hpar : parent (((23382741615058 + 1617367496813778567168 * w) - 82) / 288) = 23382741615058 + 1617367496813778567168 * w := by unfold parent; omega
  have hshield : Row314TwoFamilyIndependentFootprints.Shield (5126226340114 + 354577405862133891072 * w) :=
    shield_ray5 (t := 1985 + 137438953472 * w) (by ring)
  have hstockC : stock (5126226340114 + 354577405862133891072 * w) = 2 ^ 30 * (5126226340114 + 354577405862133891072 * w) :=
    stock_shield (live_of_576 (by omega) (by omega)) (by omega) (by omega) hshield
  have hstockB : 2 ^ 30 * (23382741615058 + 1617367496813778567168 * w) ≤ stock (23382741615058 + 1617367496813778567168 * w) :=
    stock_ge (live_of_576 (by omega) (by omega)) (by omega) (by omega)
  refine crossed_old_of (c := (5126226340114 + 354577405862133891072 * w)) (B := (23382741615058 + 1617367496813778567168 * w)) (L := 20) (j := 34)
    (by omega) (by omega) hpar h1 h2 ?_
  refine old_lt (by omega) hDisc (le_of_eq hstockC) hstockB ?_
  rw [hstockC]
  exact Nat.le_mul_of_pos_left _ (by norm_num)

theorem pay_old_chart_1985 (w : ℕ) (hDisc : ¬Discounted (23382741615058 + 1617367496813778567168 * w))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314PrepaidFrontier.old P (23382741615058 + 1617367496813778567168 * w)) : Q P (23382741615058 + 1617367496813778567168 * w) :=
  pay_old_of_crossed inv (by unfold parent; omega) (crossed_old_chart_1985 w hDisc) below

theorem pay_rank_chart_1985 (w : ℕ) (hDisc : ¬Discounted (23382741615058 + 1617367496813778567168 * w))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314ResidualBuyerRank.rank P (23382741615058 + 1617367496813778567168 * w)) : Q P (23382741615058 + 1617367496813778567168 * w) :=
  pay_rank_of_crossed_old inv (by unfold parent; omega) (crossed_old_chart_1985 w hDisc) below

theorem crossed_old_chart_2497 (w : ℕ) (hDisc : ¬Discounted (29407905059986 + 12635683568857645056 * w)) :
    Row314PaidCrossed.Crossed Row314PrepaidFrontier.old (((29407905059986 + 12635683568857645056 * w) - 82) / 288) := by
  obtain ⟨h1, h2⟩ := Row314InitialArmCrossing.direct_ray_five_chart_2497 w
  have hpar : parent (((29407905059986 + 12635683568857645056 * w) - 82) / 288) = 29407905059986 + 12635683568857645056 * w := by unfold parent; omega
  have hshield : Row314TwoFamilyIndependentFootprints.Shield (6447130110226 + 2770135983297921024 * w) :=
    shield_ray5 (t := 2497 + 1073741824 * w) (by ring)
  have hstockC : stock (6447130110226 + 2770135983297921024 * w) = 2 ^ 30 * (6447130110226 + 2770135983297921024 * w) :=
    stock_shield (live_of_576 (by omega) (by omega)) (by omega) (by omega) hshield
  have hstockB : 2 ^ 30 * (29407905059986 + 12635683568857645056 * w) ≤ stock (29407905059986 + 12635683568857645056 * w) :=
    stock_ge (live_of_576 (by omega) (by omega)) (by omega) (by omega)
  refine crossed_old_of (c := (6447130110226 + 2770135983297921024 * w)) (B := (29407905059986 + 12635683568857645056 * w)) (L := 20) (j := 27)
    (by omega) (by omega) hpar h1 h2 ?_
  refine old_lt (by omega) hDisc (le_of_eq hstockC) hstockB ?_
  rw [hstockC]
  exact Nat.le_mul_of_pos_left _ (by norm_num)

theorem pay_old_chart_2497 (w : ℕ) (hDisc : ¬Discounted (29407905059986 + 12635683568857645056 * w))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314PrepaidFrontier.old P (29407905059986 + 12635683568857645056 * w)) : Q P (29407905059986 + 12635683568857645056 * w) :=
  pay_old_of_crossed inv (by unfold parent; omega) (crossed_old_chart_2497 w hDisc) below

theorem pay_rank_chart_2497 (w : ℕ) (hDisc : ¬Discounted (29407905059986 + 12635683568857645056 * w))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314ResidualBuyerRank.rank P (29407905059986 + 12635683568857645056 * w)) : Q P (29407905059986 + 12635683568857645056 * w) :=
  pay_rank_of_crossed_old inv (by unfold parent; omega) (crossed_old_chart_2497 w hDisc) below

theorem crossed_old_chart_2653 (w : ℕ) (hDisc : ¬Discounted (35149159178002 + 15629716134964267083387673509888 * w)) :
    Row314PaidCrossed.Crossed Row314PrepaidFrontier.old (((35149159178002 + 15629716134964267083387673509888 * w) - 82) / 288) := by
  obtain ⟨h1, h2⟩ := Row314InitialArmCrossing.direct_ray_five_chart_2653 w
  have hpar : parent (((35149159178002 + 15629716134964267083387673509888 * w) - 82) / 288) = 35149159178002 + 15629716134964267083387673509888 * w := by unfold parent; omega
  have hshield : Row314TwoFamilyIndependentFootprints.Shield (6849592977682 + 3045796724156767493854932762624 * w) :=
    shield_ray5 (t := 2653 + 1180591620717411303424 * w) (by ring)
  have hstockC : stock (6849592977682 + 3045796724156767493854932762624 * w) = 2 ^ 30 * (6849592977682 + 3045796724156767493854932762624 * w) :=
    stock_shield (live_of_576 (by omega) (by omega)) (by omega) (by omega) hshield
  have hstockB : 2 ^ 30 * (35149159178002 + 15629716134964267083387673509888 * w) ≤ stock (35149159178002 + 15629716134964267083387673509888 * w) :=
    stock_ge (live_of_576 (by omega) (by omega)) (by omega) (by omega)
  refine crossed_old_of (c := (6849592977682 + 3045796724156767493854932762624 * w)) (B := (35149159178002 + 15629716134964267083387673509888 * w)) (L := 23) (j := 64)
    (by omega) (by omega) hpar h1 h2 ?_
  refine old_lt (by omega) hDisc (le_of_eq hstockC) hstockB ?_
  rw [hstockC]
  exact Nat.le_mul_of_pos_left _ (by norm_num)

theorem pay_old_chart_2653 (w : ℕ) (hDisc : ¬Discounted (35149159178002 + 15629716134964267083387673509888 * w))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314PrepaidFrontier.old P (35149159178002 + 15629716134964267083387673509888 * w)) : Q P (35149159178002 + 15629716134964267083387673509888 * w) :=
  pay_old_of_crossed inv (by unfold parent; omega) (crossed_old_chart_2653 w hDisc) below

theorem pay_rank_chart_2653 (w : ℕ) (hDisc : ¬Discounted (35149159178002 + 15629716134964267083387673509888 * w))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314ResidualBuyerRank.rank P (35149159178002 + 15629716134964267083387673509888 * w)) : Q P (35149159178002 + 15629716134964267083387673509888 * w) :=
  pay_rank_of_crossed_old inv (by unfold parent; omega) (crossed_old_chart_2653 w hDisc) below

theorem crossed_old_chart_3009 (w : ℕ) (hDisc : ¬Discounted (35433068504914 + 25877879949020457074688 * w)) :
    Row314PaidCrossed.Crossed Row314PrepaidFrontier.old (((35433068504914 + 25877879949020457074688 * w) - 82) / 288) := by
  obtain ⟨h1, h2⟩ := Row314InitialArmCrossing.direct_ray_five_chart_3009 w
  have hpar : parent (((35433068504914 + 25877879949020457074688 * w) - 82) / 288) = 35433068504914 + 25877879949020457074688 * w := by unfold parent; omega
  have hshield : Row314TwoFamilyIndependentFootprints.Shield (7768033880338 + 5673238493794142257152 * w) :=
    shield_ray5 (t := 3009 + 2199023255552 * w) (by ring)
  have hstockC : stock (7768033880338 + 5673238493794142257152 * w) = 2 ^ 30 * (7768033880338 + 5673238493794142257152 * w) :=
    stock_shield (live_of_576 (by omega) (by omega)) (by omega) (by omega) hshield
  have hstockB : 2 ^ 30 * (35433068504914 + 25877879949020457074688 * w) ≤ stock (35433068504914 + 25877879949020457074688 * w) :=
    stock_ge (live_of_576 (by omega) (by omega)) (by omega) (by omega)
  refine crossed_old_of (c := (7768033880338 + 5673238493794142257152 * w)) (B := (35433068504914 + 25877879949020457074688 * w)) (L := 20) (j := 38)
    (by omega) (by omega) hpar h1 h2 ?_
  refine old_lt (by omega) hDisc (le_of_eq hstockC) hstockB ?_
  rw [hstockC]
  exact Nat.le_mul_of_pos_left _ (by norm_num)

theorem pay_old_chart_3009 (w : ℕ) (hDisc : ¬Discounted (35433068504914 + 25877879949020457074688 * w))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314PrepaidFrontier.old P (35433068504914 + 25877879949020457074688 * w)) : Q P (35433068504914 + 25877879949020457074688 * w) :=
  pay_old_of_crossed inv (by unfold parent; omega) (crossed_old_chart_3009 w hDisc) below

theorem pay_rank_chart_3009 (w : ℕ) (hDisc : ¬Discounted (35433068504914 + 25877879949020457074688 * w))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314ResidualBuyerRank.rank P (35433068504914 + 25877879949020457074688 * w)) : Q P (35433068504914 + 25877879949020457074688 * w) :=
  pay_rank_of_crossed_old inv (by unfold parent; omega) (crossed_old_chart_3009 w hDisc) below

theorem crossed_old_chart_4033 (w : ℕ) (hDisc : ¬Discounted (47483395394770 + 13249474533898474022240256 * w)) :
    Row314PaidCrossed.Crossed Row314PrepaidFrontier.old (((47483395394770 + 13249474533898474022240256 * w) - 82) / 288) := by
  obtain ⟨h1, h2⟩ := Row314InitialArmCrossing.direct_ray_five_chart_4033 w
  have hpar : parent (((47483395394770 + 13249474533898474022240256 * w) - 82) / 288) = 47483395394770 + 13249474533898474022240256 * w := by unfold parent; omega
  have hshield : Row314TwoFamilyIndependentFootprints.Shield (10409841420562 + 2904698108822600835661824 * w) :=
    shield_ray5 (t := 4033 + 1125899906842624 * w) (by ring)
  have hstockC : stock (10409841420562 + 2904698108822600835661824 * w) = 2 ^ 30 * (10409841420562 + 2904698108822600835661824 * w) :=
    stock_shield (live_of_576 (by omega) (by omega)) (by omega) (by omega) hshield
  have hstockB : 2 ^ 30 * (47483395394770 + 13249474533898474022240256 * w) ≤ stock (47483395394770 + 13249474533898474022240256 * w) :=
    stock_ge (live_of_576 (by omega) (by omega)) (by omega) (by omega)
  refine crossed_old_of (c := (10409841420562 + 2904698108822600835661824 * w)) (B := (47483395394770 + 13249474533898474022240256 * w)) (L := 20) (j := 47)
    (by omega) (by omega) hpar h1 h2 ?_
  refine old_lt (by omega) hDisc (le_of_eq hstockC) hstockB ?_
  rw [hstockC]
  exact Nat.le_mul_of_pos_left _ (by norm_num)

theorem pay_old_chart_4033 (w : ℕ) (hDisc : ¬Discounted (47483395394770 + 13249474533898474022240256 * w))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314PrepaidFrontier.old P (47483395394770 + 13249474533898474022240256 * w)) : Q P (47483395394770 + 13249474533898474022240256 * w) :=
  pay_old_of_crossed inv (by unfold parent; omega) (crossed_old_chart_4033 w hDisc) below

theorem pay_rank_chart_4033 (w : ℕ) (hDisc : ¬Discounted (47483395394770 + 13249474533898474022240256 * w))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314ResidualBuyerRank.rank P (47483395394770 + 13249474533898474022240256 * w)) : Q P (47483395394770 + 13249474533898474022240256 * w) :=
  pay_rank_of_crossed_old inv (by unfold parent; omega) (crossed_old_chart_4033 w hDisc) below

theorem crossed_old_chart_4891 (w : ℕ) (hDisc : ¬Discounted (81984381279634 + 316501751733026408438600388575232 * w)) :
    Row314PaidCrossed.Crossed Row314PrepaidFrontier.old (((81984381279634 + 316501751733026408438600388575232 * w) - 82) / 288) := by
  obtain ⟨h1, h2⟩ := Row314InitialArmCrossing.direct_ray_five_chart_4891 w
  have hpar : parent (((81984381279634 + 316501751733026408438600388575232 * w) - 82) / 288) = 81984381279634 + 316501751733026408438600388575232 * w := by unfold parent; omega
  have hshield : Row314TwoFamilyIndependentFootprints.Shield (12623387191570 + 48732747586508279901678924201984 * w) :=
    shield_ray5 (t := 4891 + 18889465931478580854784 * w) (by ring)
  have hstockC : stock (12623387191570 + 48732747586508279901678924201984 * w) = 2 ^ 30 * (12623387191570 + 48732747586508279901678924201984 * w) :=
    stock_shield (live_of_576 (by omega) (by omega)) (by omega) (by omega) hshield
  have hstockB : 2 ^ 30 * (81984381279634 + 316501751733026408438600388575232 * w) ≤ stock (81984381279634 + 316501751733026408438600388575232 * w) :=
    stock_ge (live_of_576 (by omega) (by omega)) (by omega) (by omega)
  refine crossed_old_of (c := (12623387191570 + 48732747586508279901678924201984 * w)) (B := (81984381279634 + 316501751733026408438600388575232 * w)) (L := 29) (j := 62)
    (by omega) (by omega) hpar h1 h2 ?_
  refine old_lt (by omega) hDisc (le_of_eq hstockC) hstockB ?_
  rw [hstockC]
  exact Nat.le_mul_of_pos_left _ (by norm_num)

theorem pay_old_chart_4891 (w : ℕ) (hDisc : ¬Discounted (81984381279634 + 316501751733026408438600388575232 * w))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314PrepaidFrontier.old P (81984381279634 + 316501751733026408438600388575232 * w)) : Q P (81984381279634 + 316501751733026408438600388575232 * w) :=
  pay_old_of_crossed inv (by unfold parent; omega) (crossed_old_chart_4891 w hDisc) below

theorem pay_rank_chart_4891 (w : ℕ) (hDisc : ¬Discounted (81984381279634 + 316501751733026408438600388575232 * w))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314ResidualBuyerRank.rank P (81984381279634 + 316501751733026408438600388575232 * w)) : Q P (81984381279634 + 316501751733026408438600388575232 * w) :=
  pay_rank_of_crossed_old inv (by unfold parent; omega) (crossed_old_chart_4891 w hDisc) below

#print axioms gcd_excl
#print axioms stock_shield
#print axioms stock_ge
#print axioms old_lt
#print axioms crossed_old_of
#print axioms pay_rank_of_crossed_old
#print axioms crossed_old_chart_16
#print axioms pay_rank_chart_4891

end CollatzConjecture.Row314InitialArmTransfer
