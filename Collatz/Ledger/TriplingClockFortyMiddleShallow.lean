import Collatz.Ledger.TriplingClockFortyOneShallow
import Collatz.Ledger.TriplingAffineCofactorCharts

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

def triplingClockFortyMiddleShallowOffset (D : ℕ) : ℕ := if D = 14 then 1 else 2

def triplingClockFortyMiddleShallowExponent : ℕ → ℕ
  | 4 | 5 => 16
  | 6 => 15
  | 7 | 8 => 13
  | 9 => 12
  | 10 => 11
  | 11 | 12 => 6
  | 13 | 14 => 7
  | 15 => 2
  | 16 | 17 => 4
  | _ => 5

def triplingClockFortyMiddleShallowPrice (D : ℕ) : ℕ :=
  if D ≤ 6 then 2 ^ 33 else if D ≤ 10 then 2 ^ 31 else if D ≤ 12 then 2 ^ 29 else
    if D ≤ 15 then 2 ^ 28 else if D ≤ 17 then 2 ^ 27 else 11 * 2 ^ 23

private theorem clock40MiddleReference : ∀ D : Fin 19, 4 ≤ D.val →
    TriplingScaledClockReplay D.val 40 0 (triplingClockFortyMiddleShallowExponent D.val)
      (triplingClockFortyMiddleShallowOffset D.val) 1 := by decide

theorem triplingClockFortyMiddleShallowLanding {D u v : ℕ} (hlo : 4 ≤ D) (hhi : D ≤ 18)
    (hshape : 3 ^ D * u = 1 + 2 ^ 40 * v) :
    shortcutStep^[40] u = triplingClockFortyMiddleShallowOffset D +
      3 ^ triplingClockFortyMiddleShallowExponent D * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (40 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hland, hodds⟩ := clock40MiddleReference ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (by omega : 0 ≤ D) hx hland hodds

private theorem clock40MiddleBudgetCheck : ∀ D : Fin 19, 4 ≤ D.val →
    3 ^ D.val * triplingClockFortyMiddleShallowPrice D.val ≤ 2 ^ (D.val - 3 + 40) := by decide

theorem triplingClockFortyMiddleShallowBudget {d D u v : ℕ}
    (hlo : 4 ≤ D) (hhi : D ≤ 18) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 40 * v) :
    triplingClockFortyMiddleShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock40MiddleBudgetCheck ⟨D, by omega⟩ hlo
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D - 3 + 40 ≤ d + 40))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 40) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private def clock40NineFamily : TriplingAffineCofactorFamily := ⟨1458, 1193, 2 ^ 27, 1, 0, 9, 0⟩
private def clock40EightyOneFamily : TriplingAffineCofactorFamily := ⟨1458, 1193, 2 ^ 27, 1, 0, 81, 2⟩
private def clock40PlusTwoFamily : TriplingAffineCofactorFamily := ⟨486, 221, 2 ^ 28, 1, 0, 9, 2⟩
private def clock40TwoFortyThreeFamily : TriplingAffineCofactorFamily := ⟨1458, 1193, 11 * 2 ^ 23, 1, 0, 243, 2⟩

private theorem clock40NineChecked :
    (⟨0, 0, [⟨9773055, 14, 0, 4, true, 0, 13, true⟩, ⟨42949, 3, 2, 0, true, 13, 2, true⟩], (3, 1)⟩ :
      TriplingAffineCofactorChart).checked clock40NineFamily = true := by decide

private theorem clock40EightyOneChecked :
    (⟨0, 0, [⟨9773055, 14, 0, 4, true, 0, 13, true⟩], (13, 0)⟩ :
      TriplingAffineCofactorChart).checked clock40EightyOneFamily = true := by decide

private theorem clock40PlusTwoChecked :
    (⟨0, 0, [⟨84978, 8, 0, 2, false, 1, 8, true⟩, ⟨679698, 11, 0, 3, false, 7, 10, true⟩], (11, 1)⟩ :
      TriplingAffineCofactorChart).checked clock40PlusTwoFamily = true := by decide

private theorem clock40TwoFortyThreeChecked :
    (⟨0, 0, [⟨597, 0, 0, 1, true, 1, 0, true⟩, ⟨4886568, 13, 0, 4, false, 0, 13, true⟩,
      ⟨96634, 1, 4, 0, true, 12, 0, true⟩, ⟨39092409, 16, 0, 3, false, 0, 15, false⟩], (15, 0)⟩ :
      TriplingAffineCofactorChart).checked clock40TwoFortyThreeFamily = true := by decide

private theorem clock40Nine {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 1193) (hbudget : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (9 * v) := by
  simpa only [clock40NineFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock40NineChecked hr (Nat.mod_one _).symm hbudget hbelow

private theorem clock40Window {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v z C : ℕ} (hv : Odd v) (h9 : P v ↔ P (9 * v)) (hz : 4 < z)
    (hc : 1048576 * triplingPositiveSmallPhaseBase 1 (z - 1) < C) (hbudget : C * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingMixedPhaseLabel v (z / 2) (z % 2)) := by
  have hbase : triplingPositiveSmallPhaseBase v (z - 1) ≤ triplingPositiveSmallPhaseBase 1 (z - 1) * v := by
    unfold triplingPositiveSmallPhaseBase
    rw [mul_one, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add hv.pos le_rfl
  have hcost : 1048576 * triplingPositiveSmallPhaseBase v (z - 1) < W b := calc
    _ ≤ 1048576 * (triplingPositiveSmallPhaseBase 1 (z - 1) * v) := Nat.mul_le_mul_left _ hbase
    _ < b := by rw [← mul_assoc]; exact (Nat.mul_lt_mul_of_pos_right hc hv.pos).trans_le hbudget
    _ ≤ W b := (extendedTriplingWeight_ge _).trans (hW.1 _)
  exact h9.trans (triplingPositive_smallPhaseCapWindow hp hW.2.1 hv (a := 4) (by decide) hz hcost hbelow)

private theorem clock40FourGuards {v i : ℕ} (hi : 4 ≤ i) (hj : i ≤ 14) (hr : v % 81 = 59) :
    triplingPositivePhasedFourBase i 0 v % 243 ≠ 1 ∧
      triplingPositivePhasedFourBase i 0 v % 243 ≠ 226 := by
  unfold triplingPositivePhasedFourBase
  rw [← mul_assoc]
  interval_cases i <;> norm_num <;> omega

private theorem clock40PureWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v z C : ℕ} (hv : Odd v) (hr : v % 81 = 59) (hz : 4 ≤ z) (hmax : z ≤ 15)
    (hc : triplingPositivePhasedFourWindowPrice z 0 ≤ C) (hbudget : C * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ 4 * v) ↔ P (3 ^ z * v) := by
  have hunit : v % 3 = 2 := by rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 81), hr]
  have hwindow := triplingPositive_phaseWindowFromFour hp hW (a := 4) (z := z) (e := 0)
    (by decide) hz (by decide) hv (by simpa only [pow_zero, one_mul] using hunit)
    (fun i hl hh => clock40FourGuards hl (by omega) hr)
    ((Nat.mul_le_mul_right _ hc).trans hbudget) hbelow
  simpa only [triplingMixedPhaseLabel, ite_true] using hwindow

private theorem clock40MiddleSix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 81 = 59) (hbudget : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 + 3 ^ 7 * v) ↔ P (3 ^ 6 * v) := by
  let c := 6 + 32768 * v
  have h81 : c % 81 = 10 := by dsimp [c]; omega
  have avoid (r : ℕ) (hn : r % 81 ≠ 10) : c % 243 ≠ r := by
    intro he
    apply hn
    rw [← he, Nat.mod_mod_of_dvd c (by decide : 81 ∣ 243), h81]
  have hlight := triplingEvenHelper_weight_of_residues hW (c := c) (by dsimp [c]; omega)
    (by dsimp [c]; omega) (by dsimp [c]; omega) (avoid 1 (by decide)) (avoid 226 (by decide))
  have h9 : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 81), h81]
  have hb : c < b := by
    have hi : 6 + 32768 * v < 2 ^ 28 * v := by have := hv.pos; omega
    exact hi.trans_le hbudget
  have hpw := hlight.le.trans_lt (hb.trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _)))
  have hh := triplingPositive_sixPhaseBridge hp (i := 5) (e := 1) (by decide) (by decide) hv
    (by exact h9) (by exact hpw) hbelow
  simpa only [triplingMixedPhaseLabel, ite_true, ite_false, one_ne_zero] using hh

theorem triplingClockFortyMiddleShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b D u v : ℕ} (hlo : 4 ≤ D) (hhi : D ≤ 18) (hshape : 3 ^ D * u = 1 + 2 ^ 40 * v)
    (hv : Odd v) (hbudget : triplingClockFortyMiddleShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingClockFortyMiddleShallowOffset D + 3 ^ triplingClockFortyMiddleShallowExponent D * v) := by
  have h162 : v % 162 = 59 := triplingUpperCofactorResidue (m := 4) (r := 59) hlo (by decide) hshape hv (by decide)
  have h81 : v % 81 = 59 := by rw [← Nat.mod_mod_of_dvd v (by decide : 81 ∣ 162), h162]
  have hunit : v % 3 ≠ 0 := by rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 81), h81]; decide
  have h486 (h : 5 ≤ D) : v % 486 = 221 :=
    triplingUpperCofactorResidue (m := 5) (r := 221) h (by decide) hshape hv (by decide)
  have h1458 (h : 6 ≤ D) : v % 1458 = 1193 :=
    triplingUpperCofactorResidue (m := 6) (r := 1193) h (by decide) hshape hv (by decide)
  let C := triplingClockFortyMiddleShallowPrice D
  have h9 (h : D ≤ 14) : P v ↔ P (9 * v) := by
    have hcap : 2 ^ 27 ≤ C := by dsimp [C]; interval_cases D <;> decide
    by_cases hd : 6 ≤ D
    · exact clock40Nine hp hW (h1458 hd) ((Nat.mul_le_mul_right _ hcap).trans hbudget) hbelow
    · have hc : 2 ^ 33 = C := by dsimp [C]; interval_cases D <;> decide
      exact (triplingOddNine_of_unitWithBudget hp hW hv hunit (by rwa [hc]) hbelow).symm
  have hbefore (h : D ≤ 14) : P v ↔ P (3 ^ 4 * v) := by
    have hbudget' : 2 ^ 28 * v ≤ b := by
      exact (Nat.mul_le_mul_right v (show 2 ^ 28 ≤ C by dsimp [C]; interval_cases D <;> decide)).trans hbudget
    have hh := clock40Window hp hW hv (h9 h) (z := 8) (by decide) (by decide) hbudget' hbelow
    simpa only [triplingMixedPhaseLabel, ite_true] using hh
  by_cases hhigh : D ≤ 10
  · let i := triplingClockFortyMiddleShallowExponent D - 2
    have hi : 9 ≤ i ∧ i ≤ 14 ∧ triplingClockFortyMiddleShallowExponent D = i + 2 ∧
        triplingClockFortyMiddleShallowOffset D = 2 := by dsimp [i]; interval_cases D <;> decide
    have hw : triplingPositivePhasedFourWindowPrice (i + 1) 0 ≤ C := by
      dsimp [i, C]; interval_cases D <;> decide
    have hlast : 19 + 2 ^ 14 * 3 ^ (i - 4) < C := by dsimp [i, C]; interval_cases D <;> decide
    have hprice : 19 + 2 ^ 14 * (3 ^ (i - 4) * v) < b := by
      rw [← mul_assoc]
      exact ((show 19 + 2 ^ 14 * 3 ^ (i - 4) * v ≤ (19 + 2 ^ 14 * 3 ^ (i - 4)) * v by
        rw [add_mul]; exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl).trans_lt
        (Nat.mul_lt_mul_of_pos_right hlast hv.pos)).trans_le hbudget
    have h0 := (hbefore (by omega)).trans (clock40PureWindow hp hW hv h81 (z := i + 1)
      (by omega) (by omega) hw hbudget hbelow)
    have hh := triplingPositive_nextFromMixedOfPrice hp hW (i := i) (by omega) hv hprice hbelow
    rw [hi.2.2.1, hi.2.2.2]
    simpa only [triplingMixedPhaseLabel, ite_false, one_ne_zero] using h0.trans hh.symm
  have hd : D = 11 ∨ D = 12 ∨ D = 13 ∨ D = 14 ∨ D = 15 ∨ D = 16 ∨ D = 17 ∨ D = 18 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [triplingClockFortyMiddleShallowOffset, triplingClockFortyMiddleShallowExponent]
  · exact clock40Window hp hW hv (h9 (by decide)) (z := 9) (by decide) (by decide) hbudget hbelow
  · exact clock40Window hp hW hv (h9 (by decide)) (z := 9) (by decide) (by decide) hbudget hbelow
  · exact (hbefore (by decide)).trans ((clock40PureWindow hp hW hv h81 (z := 6)
      (by decide) (by decide) (by decide) hbudget hbelow).trans (clock40MiddleSix hp hW hv h81 hbudget hbelow).symm)
  · have hh := (hbefore (by decide)).trans (clock40PureWindow hp hW hv h81 (z := 6)
      (by decide) (by decide) (by decide) hbudget hbelow)
    have h := triplingRationalBridgePhase hp (X := v) (n := 0) (E := 7) (i := 6) hv (by decide)
    exact hh.trans (by
      simpa only [pow_zero, one_mul, triplingMixedPhaseLabel, ite_true, Nat.zero_mod,
        show (3 : ℕ) ^ 7 = 2187 by decide] using h.symm)
  · simpa only [clock40PlusTwoFamily, one_mul, add_zero, Nat.add_comm] using
      triplingAgreement_of_affineCofactorChart hp hW clock40PlusTwoChecked (h486 (by decide))
        (Nat.mod_one _).symm hbudget hbelow
  · simpa only [clock40EightyOneFamily, one_mul, add_zero, Nat.add_comm] using
      triplingAgreement_of_affineCofactorChart hp hW clock40EightyOneChecked (h1458 (by decide))
        (Nat.mod_one _).symm hbudget hbelow
  · simpa only [clock40EightyOneFamily, one_mul, add_zero, Nat.add_comm] using
      triplingAgreement_of_affineCofactorChart hp hW clock40EightyOneChecked (h1458 (by decide))
        (Nat.mod_one _).symm hbudget hbelow
  · simpa only [clock40TwoFortyThreeFamily, one_mul, add_zero, Nat.add_comm] using
      triplingAgreement_of_affineCofactorChart hp hW clock40TwoFortyThreeChecked (h1458 (by decide))
        (Nat.mod_one _).symm hbudget hbelow

#print axioms triplingClockFortyMiddleShallowLanding
#print axioms triplingClockFortyMiddleShallowBudget
#print axioms triplingClockFortyMiddleShallowComparison

end CollatzConjecture

