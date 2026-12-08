import Collatz.Ledger.TriplingClockFortyFiveShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

private theorem clock44Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock44PureFromLanding {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {E v : ℕ} (hE : 1 ≤ E) (hv : Odd v) : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
  have h := triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)
  simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using h

private theorem clock44WeightLower {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) (b : ℕ) :
    b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)

private theorem clock44AffinePrice {a s B b v : ℕ} (hv : Odd v) (hcoef : a + s < B)
    (hprice : B * v ≤ b) : a + s * v < b := by
  have h : a + s * v ≤ (a + s) * v := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  exact h.trans_lt ((Nat.mul_lt_mul_of_pos_right hcoef hv.pos).trans_le hprice)

def triplingPositiveFourBase (i v : ℕ) : ℕ := 4 + 2 ^ (2 * i + 2) * (3 * v)

theorem triplingPositive_fourBaseAdmissible {i v : ℕ} (hunit : v % 3 = 2) :
    triplingPositiveFourBase i v % 9 = 1 := by
  have hm : 2 ^ (2 * i + 2) % 3 = 1 := by
    have h : Nat.ModEq 3 4 1 := by decide
    rw [show 2 * i + 2 = 2 * (i + 1) by omega, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    simpa only [Nat.ModEq, one_pow, show (1 : ℕ) % 3 = 1 by decide] using h.pow (i + 1)
  have hc : (2 ^ (2 * i + 2) * v) % 3 = 2 := by rw [Nat.mul_mod, hm, hunit]
  unfold triplingPositiveFourBase
  rw [show 2 ^ (2 * i + 2) * (3 * v) = 3 * (2 ^ (2 * i + 2) * v) by ring]
  omega

/-- The references 4 and 35 supply an adjacent pure-phase comparison at
every index at least four. Its helper is admissible for every even-clock cofactor. -/
theorem triplingPositive_nextPure_fromFour {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b v i : ℕ} (hi : 4 ≤ i) (hv : Odd v)
    (hunit : v % 3 = 2) (hprice : W (triplingPositiveFourBase i v) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ i * v) ↔ P (3 ^ (i + 1) * v) := by
  have h := triplingPositive_mixedAnchorBridge hp (A := 4) (H := 2 * i + 2) (m := 1)
    (l := 2) (r := 10) (ol := 0) (or := 3) (kl := i) (kr := i - 4)
    (il := i) (ir := i + 1) (el := 0) (er := 0) (by decide) hv (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by simpa only [pow_one, triplingPositiveFourBase] using triplingPositive_fourBaseAdmissible (i := i) hunit)
    (by simpa only [pow_one, triplingPositiveFourBase] using hprice) hbelow
  simpa only [triplingMixedPhaseLabel, ite_true] using h

private theorem clock44NextFour {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v i : ℕ} (hlo : 7 ≤ i) (hhi : i ≤ 10) (hv : Odd v) (hunit : v % 3 = 2) (hr : v % 243 = 29)
    (hraw : 2 ^ 24 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ i * v) ↔ P (3 ^ (i + 1) * v) := by
  let c := triplingPositiveFourBase i v
  have hf : c = 4 + (2 ^ (2 * i + 2) * 3) * v := by simp only [c, triplingPositiveFourBase, mul_assoc]
  have h16 : c % 16 = 4 := by rw [hf]; interval_cases i <;> norm_num <;> omega
  have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have hcharges : c % 243 ≠ 1 ∧ c % 243 ≠ 226 := by
    rw [hf]
    interval_cases i <;> norm_num <;> omega
  have hl := triplingEvenHelper_weight_of_residues hW he (by omega) (by omega) hcharges.1 hcharges.2
  have hprice : c < b := by
    dsimp only [c, triplingPositiveFourBase]
    rw [← mul_assoc]
    exact clock44AffinePrice hv (by interval_cases i <;> decide) hraw
  exact triplingPositive_nextPure_fromFour hp (by omega) hv hunit
    (hl.le.trans_lt (hprice.trans_le (clock44WeightLower hW b))) hbelow

private theorem clock44TwoIndex {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v i : ℕ} (hlo : 10 ≤ i) (hhi : i ≤ 12) (hv : Odd v) (h1 : v % 9 ≠ 1) (h3 : v % 9 ≠ 3)
    (hraw : 2 ^ 29 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ i * v) ↔ P (3 ^ (i + 2) * v) := by
  have hprice : triplingPositiveTwoIndexBase i v < b := by
    unfold triplingPositiveTwoIndexBase
    rw [← mul_assoc]
    exact clock44AffinePrice hv (by interval_cases i <;> decide) hraw
  exact triplingPositive_twoIndexBridge_of_modNine hp hW hlo hhi hv h1 h3 hprice hbelow

def triplingPositiveDiscountedEntryPrice (j : ℕ) : ℕ :=
  max (triplingPositiveBeforePurePrice 10) (triplingPositiveMixedProxy (max 14 j) 1 + 1)

/-- The cheaper entry at pure phase ten can feed both two-index bridges
and the protected high window. -/
theorem triplingAgreement_of_discountedProtectedEntry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v j e : ℕ} (hj : 13 ≤ j) (he : e ≤ 1) (hv : Odd v) (hunit : v % 3 ≠ 0)
    (h1 : v % 9 ≠ 1) (h3 : v % 9 ≠ 3) (hprice : triplingPositiveDiscountedEntryPrice j * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (triplingMixedPhaseLabel v j e) := by
  have hentry : triplingPositiveBeforePurePrice 10 * v ≤ b :=
    (Nat.mul_le_mul_right v (le_max_left _ _)).trans hprice
  have hraw : 2 ^ 29 * v ≤ b :=
    (Nat.mul_le_mul_right v (by decide : 2 ^ 29 ≤ triplingPositiveBeforePurePrice 10)).trans hentry
  have hcoef : triplingPositiveMixedProxy (max 14 j) 1 < triplingPositiveDiscountedEntryPrice j :=
    (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hc : triplingPositiveMixedProxy (max 14 j) v < b := by
    unfold triplingPositiveMixedProxy at hcoef ⊢
    rw [mul_one] at hcoef
    rw [← mul_assoc]
    exact clock44AffinePrice hv hcoef hprice
  have hstart := triplingAgreement_of_mixedEntryBeforePure hp hW (p := 10) (by decide) hv hunit hentry hbelow
  have h12 := clock44TwoIndex hp hW (i := 10) (by decide) (by decide) hv h1 h3 hraw hbelow
  have h14 := clock44TwoIndex hp hW (i := 12) (by decide) (by decide) hv h1 h3 hraw hbelow
  exact hstart.trans (h12.trans (h14.trans (triplingPositive_protectedPhaseWindow hp hW
    (by decide : 13 ≤ 14) hj (by decide : (0 : ℕ) ≤ 1) he hv hc hbelow)))

private theorem clock44ShortHigh {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v j : ℕ} (hj : j = 11 ∨ j = 12) (hv : Odd v) (hunit : v % 3 = 2) (hr : v % 243 = 29)
    (hprice : triplingPositiveBeforePurePrice 9 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingMixedPhaseLabel v j 1) := by
  have h24 : 2 ^ 24 * v ≤ b :=
    (Nat.mul_le_mul_right v (by decide : 2 ^ 24 ≤ triplingPositiveBeforePurePrice 9)).trans hprice
  have h29 : 2 ^ 29 * v ≤ b :=
    (Nat.mul_le_mul_right v (by decide : 2 ^ 29 ≤ triplingPositiveBeforePurePrice 9)).trans hprice
  have hstart := triplingAgreement_of_mixedEntryBeforePure hp hW (p := 9) (by decide) hv
    (by rw [hunit]; decide) hprice hbelow
  have h11 := hstart.trans ((clock44NextFour hp hW (i := 9) (by decide) (by decide) hv hunit hr h24 hbelow).trans
    (clock44NextFour hp hW (i := 10) (by decide) (by decide) hv hunit hr h24 hbelow))
  have h9 : v % 9 = 2 := by rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 243), hr]
  rcases hj with rfl | rfl
  · let c := triplingPositiveMixedProxy 11 v
    have hm : c % 81 = 28 := by dsimp [c, triplingPositiveMixedProxy]; omega
    have hc9 : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 81), hm]
    have hcharge (r : ℕ) (h : r % 81 ≠ 28) : c % 243 ≠ r := by
      intro he
      apply h
      rw [← he, Nat.mod_mod_of_dvd c (by decide : 81 ∣ 243), hm]
    have hcost : c < b := by
      dsimp only [c, triplingPositiveMixedProxy]
      rw [← mul_assoc]
      exact clock44AffinePrice hv (by decide) h29
    exact h11.trans (triplingPositive_mixedEndpoint_ofProxyResidue hp hW (i := 11) (by decide)
      hv hc9 (hcharge 1 (by decide)) (hcharge 226 (by decide)) hcost hbelow)
  · have h13 := clock44TwoIndex hp hW (i := 11) (by decide) (by decide)
      hv (by rw [h9]; decide) (by rw [h9]; decide) h29 hbelow
    have hlast : 19 + 2 ^ 14 * (3 ^ (12 - 4) * v) < b := by
      rw [← mul_assoc]
      exact clock44AffinePrice hv (by decide) h29
    exact h11.trans (h13.trans ((triplingPositive_nextFromMixedOfPrice hp hW (i := 12) (by decide)
      hv hlast hbelow).symm))

private def clock44NineFamily : TriplingAffineCofactorFamily := ⟨1458, 29, 3 * 2 ^ 28, 1, 0, 9, 0⟩

private theorem clock44NineChecked :
    (⟨0, 0, [⟨14850, 10, 0, 3, true, 0, 9, true⟩, ⟨951426, 16, 0, 4, false, 2, 8, true⟩,
      ⟨29730, 11, 0, 1, false, 7, 2, true⟩, ⟨16723, 7, 2, 0, false, 4, 0, true⟩,
      ⟨784, 1, 3, 0, true, 6, 0, true⟩], (1, 1)⟩ :
      TriplingAffineCofactorChart).checked clock44NineFamily = true := by decide

private def clock44ThreeFamily : TriplingAffineCofactorFamily := ⟨1458, 29, 2 ^ 28, 1, 0, 3, 0⟩

private theorem clock44ThreeChecked :
    (⟨0, 0, [⟨14850, 10, 0, 3, true, 1, 10, true⟩, ⟨14880, 10, 0, 1, false, 10, 10, true⟩,
      ⟨476118, 15, 0, 4, true, 10, 15, true⟩, ⟨1396, 5, 1, 0, true, 15, 5, true⟩], (5, 1)⟩ :
      TriplingAffineCofactorChart).checked clock44ThreeFamily = true := by decide

private def clock44NineWindowPrice (z : ℕ) : ℕ :=
  max (3 * 2 ^ 28) (1048576 * triplingPositiveSmallPhaseBase 1 (z - 1) + 1)

private theorem clock44NineWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v z : ℕ} (hv : Odd v) (hr : v % 1458 = 29) (hz : 4 < z)
    (hprice : clock44NineWindowPrice z * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingMixedPhaseLabel v (z / 2) (z % 2)) := by
  have hentry : (3 * 2 ^ 28) * v ≤ b := (Nat.mul_le_mul_right v (le_max_left _ _)).trans hprice
  have hnine : P v ↔ P (9 * v) := by
    simpa only [clock44NineFamily, one_mul, add_zero] using
      triplingAgreement_of_affineCofactorChart hp hW clock44NineChecked hr (Nat.mod_one _).symm hentry hbelow
  have hbase : triplingPositiveSmallPhaseBase v (z - 1) ≤ triplingPositiveSmallPhaseBase 1 (z - 1) * v := by
    unfold triplingPositiveSmallPhaseBase
    rw [mul_one, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add hv.pos le_rfl
  have hcost : 1048576 * triplingPositiveSmallPhaseBase v (z - 1) < W b := calc
    _ ≤ 1048576 * (triplingPositiveSmallPhaseBase 1 (z - 1) * v) := Nat.mul_le_mul_left _ hbase
    _ < b := by
      rw [← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right ((Nat.lt_succ_self _).trans_le (le_max_right _ _)) hv.pos).trans_le hprice
    _ ≤ W b := clock44WeightLower hW b
  exact hnine.trans (triplingPositive_smallPhaseCapWindow hp hW.2.1 hv (a := 4) (by decide) hz hcost hbelow)

private def clock44LateBudget : EarlySignedAffine := ⟨2 ^ 26 * 7319, 2 ^ 26 * 39366⟩
private def clock44LateStart : EarlySignedAffine := ⟨7319, 39366⟩
private def clock44LateFraction (R k : ℕ) : EarlySignedAffine := ⟨(R + 7319) / 3 ^ k, 39366 / 3 ^ k⟩

private theorem clock44PlusTwentyFiveChecked :
    earlySignedCheck clock44LateBudget (clock44LateFraction 25 3) 0 (10, 1) clock44LateStart
      [⟨138780, 10, 0, 3, true, 1, 10, true⟩] = true := by decide

private theorem clock44PlusFourChecked :
    earlySignedCheck clock44LateBudget (clock44LateFraction 4 1) 0 (5, 1) clock44LateStart
      [⟨138780, 10, 0, 3, true, 1, 10, true⟩, ⟨1111077, 13, 0, 4, false, 10, 13, true⟩,
       ⟨555525, 12, 0, 3, false, 13, 12, true⟩, ⟨39061, 5, 2, 0, true, 12, 5, true⟩] = true := by decide

private theorem clock44PlusThirtyOneChecked :
    earlySignedCheck clock44LateBudget (clock44LateFraction 31 1) 0 (10, 1) clock44LateStart
      [⟨138780, 10, 0, 3, true, 1, 10, true⟩, ⟨139266, 10, 0, 3, true, 10, 10, true⟩] = true := by decide

private theorem clock44LateCompare {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v R k : ℕ} {finish : ℕ × ℕ} {path : List EarlySignedStep} (hk : k ≤ 3)
    (hchecked : earlySignedCheck clock44LateBudget (clock44LateFraction R k) 0 finish clock44LateStart path = true)
    (hr : v % 39366 = 7319) (hprice : 2 ^ 26 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((R + v) / 3 ^ k) := by
  let j := v / 39366
  have hv : v = 7319 + 39366 * j := by rw [← hr]; exact (Nat.mod_add_div _ _).symm
  have hraw : clock44LateBudget.value j ≤ b := by
    change 2 ^ 26 * 7319 + (2 ^ 26 * 39366) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hprice
  have hcmp := earlySignedCheck_sound hp hW hchecked j hraw hbelow
  change P (7319 + 39366 * j) ↔ P ((R + 7319) / 3 ^ k + (39366 / 3 ^ k) * j) at hcmp
  have he : (R + 7319) / 3 ^ k + (39366 / 3 ^ k) * j = (R + v) / 3 ^ k := by
    rw [hv]
    interval_cases k <;> norm_num <;> omega
  rwa [← hv, he] at hcmp

def triplingClockFortyFourShallowOffset (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 25 else
    if D = 23 ∨ D = 24 then 4 else
      if D = 25 then 31 else 1 + (44 - triplingUpperHalvingClock D) % 2

def triplingClockFortyFourShallowExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25 then 0 else
    triplingUpperHalvingExcess D + (44 - triplingUpperHalvingClock D + 1) / 2

private def clock44DenominatorExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 3 else if D = 23 ∨ D = 24 ∨ D = 25 then 1 else 0

def triplingClockFortyFourShallowDivisor (D : ℕ) : ℕ := 3 ^ clock44DenominatorExponent D

private def clock44Index (D : ℕ) : ℕ :=
  triplingPositiveLandingPhaseIndex (triplingClockFortyFourShallowOffset D)
    (triplingClockFortyFourShallowExponent D)

def triplingClockFortyFourShallowPrice (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25 then 2 ^ 26 else
    if D = 22 then 2 ^ 28 else
      if D = 14 then clock44NineWindowPrice 14 else
        if D ≤ 8 then triplingPositiveDiscountedEntryPrice (clock44Index D / 2) else
          if D ≤ 10 then triplingPositiveBeforePurePrice 9 else
            if D ≤ 13 then max (2 ^ 33) (1048576 * triplingPositiveSmallPhaseBase 1 (clock44Index D - 1) + 1) else
              clock44NineWindowPrice (clock44Index D)

private theorem clock44Reference : ∀ D : Fin 26, 2 ≤ D.val →
    clock44DenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 44 (clock44DenominatorExponent D.val)
        (triplingClockFortyFourShallowExponent D.val) (triplingClockFortyFourShallowOffset D.val) 1 := by decide

theorem triplingClockFortyFourShallowLanding {D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 44 * v) :
    shortcutStep^[44] u = (triplingClockFortyFourShallowOffset D +
      3 ^ triplingClockFortyFourShallowExponent D * v) / triplingClockFortyFourShallowDivisor D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (44 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock44Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [triplingClockFortyFourShallowDivisor, ← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock44BudgetCheck : ∀ D : Fin 26, 2 ≤ D.val →
    3 ^ D.val * triplingClockFortyFourShallowPrice D.val ≤ 2 ^ (D.val - 3 + 44) := by decide

private theorem clock44ShallowPrice {d D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 44 * v) :
    triplingClockFortyFourShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock44BudgetCheck ⟨D, by omega⟩ hmin
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D - 3 + 44 ≤ d + 44))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 44) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock44HighPhases : ∀ D : Fin 9, 2 ≤ D.val →
    triplingClockFortyFourShallowOffset D.val = 2 ∧ 13 ≤ triplingClockFortyFourShallowExponent D.val - 2 := by decide

private theorem clock44MiddlePhases : ∀ D : Fin 14, 11 ≤ D.val →
    triplingClockFortyFourShallowOffset D.val = 2 ∧ 4 ≤ clock44Index D.val := by decide

private theorem clock44Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (hres : v % 9 = 2)
    (hrec : 9 ≤ D → v % 1458 = 29) (hwide : 20 ≤ D → v % 39366 = 7319)
    (hbudget : triplingClockFortyFourShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((triplingClockFortyFourShallowOffset D + 3 ^ triplingClockFortyFourShallowExponent D * v) /
      triplingClockFortyFourShallowDivisor D) := by
  by_cases hlate : D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25
  · have hprice : 2 ^ 26 * v ≤ b := by
      simpa only [triplingClockFortyFourShallowPrice, ite_eq_left hlate] using hbudget
    have hres' := hwide (by omega)
    have h25 := clock44LateCompare hp hW (by decide) clock44PlusTwentyFiveChecked hres' hprice hbelow
    have h4 := clock44LateCompare hp hW (by decide) clock44PlusFourChecked hres' hprice hbelow
    have h31 := clock44LateCompare hp hW (by decide) clock44PlusThirtyOneChecked hres' hprice hbelow
    rcases hlate with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [triplingClockFortyFourShallowOffset, triplingClockFortyFourShallowExponent,
        triplingClockFortyFourShallowDivisor, clock44DenominatorExponent] at h25 h4 h31 ⊢ <;> assumption
  have hn1 : ¬ (D = 20 ∨ D = 21) := by tauto
  have hn2 : ¬ (D = 23 ∨ D = 24 ∨ D = 25) := by tauto
  simp only [triplingClockFortyFourShallowDivisor, clock44DenominatorExponent, ite_eq_right hn1,
    ite_eq_right hn2, pow_zero, Nat.div_one]
  have hunit : v % 3 = 2 := by rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 9), hres]
  have hunit' : v % 3 ≠ 0 := by rw [hunit]; decide
  have hr (h : 9 ≤ D) : v % 243 = 29 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 243 ∣ 1458), hrec h]
  by_cases h22 : D = 22
  · subst D
    norm_num [triplingClockFortyFourShallowOffset, triplingClockFortyFourShallowExponent,
      triplingUpperHalvingClock, triplingUpperHalvingExcess]
    have h : P v ↔ P (3 * v) := by
      simpa only [clock44ThreeFamily, one_mul, add_zero] using
        triplingAgreement_of_affineCofactorChart hp hW clock44ThreeChecked
          (hrec (by decide)) (Nat.mod_one _).symm hbudget hbelow
    exact h.trans (clock44PureFromLanding hp (E := 2) (by decide) hv).symm
  by_cases h14 : D = 14
  · subst D
    have hstart : P v ↔ P (3 ^ 7 * v) :=
      clock44NineWindow hp hW hv (hrec (by decide)) (z := 14) (by decide) hbudget hbelow
    have h24 : 2 ^ 24 * v ≤ b :=
      (Nat.mul_le_mul_right v (by decide : 2 ^ 24 ≤ clock44NineWindowPrice 14)).trans hbudget
    exact hstart.trans ((clock44NextFour hp hW (i := 7) (by decide) (by decide) hv
      hunit (hr (by decide)) h24 hbelow).trans (clock44PureFromLanding hp (E := 9) (by decide) hv).symm)
  by_cases hhigh : D ≤ 8
  · obtain ⟨hR, hE⟩ := clock44HighPhases ⟨D, by omega⟩ hlo
    change triplingClockFortyFourShallowOffset D = 2 at hR
    change 13 ≤ triplingClockFortyFourShallowExponent D - 2 at hE
    let E := triplingClockFortyFourShallowExponent D
    have hi : clock44Index D / 2 = E - 2 := by
      simp only [clock44Index, triplingPositiveLandingPhaseIndex, hR,
        show (2 : ℕ) ≠ 1 by decide, ite_false, E]
      omega
    have hprice : triplingPositiveDiscountedEntryPrice (E - 2) * v ≤ b := by
      rw [← hi]
      simpa only [triplingClockFortyFourShallowPrice, ite_eq_right hlate, ite_eq_right h22,
        ite_eq_right h14, ite_eq_left hhigh] using hbudget
    have h := triplingAgreement_of_discountedProtectedEntry hp hW hE (by decide : (1 : ℕ) ≤ 1)
      hv hunit' (by rw [hres]; decide) (by rw [hres]; decide) hprice hbelow
    have heq : triplingClockFortyFourShallowExponent D - 2 + 2 =
        triplingClockFortyFourShallowExponent D := by omega
    rw [hR]
    simpa only [triplingMixedPhaseLabel, one_ne_zero, ite_false, heq] using h
  by_cases h10 : D ≤ 10
  · have h9 : 9 ≤ D := by omega
    have hprec := hr h9
    have hprice : triplingPositiveBeforePurePrice 9 * v ≤ b := by
      simpa only [triplingClockFortyFourShallowPrice, ite_eq_right hlate, ite_eq_right h22,
        ite_eq_right h14, ite_eq_right hhigh, ite_eq_left h10] using hbudget
    interval_cases D
    · exact clock44ShortHigh hp hW (j := 12) (Or.inr rfl) hv hunit hprec hprice hbelow
    · exact clock44ShortHigh hp hW (j := 11) (Or.inl rfl) hv hunit hprec hprice hbelow
  by_cases h13 : D ≤ 13
  · have h11 : 11 ≤ D := by omega
    obtain ⟨hR, hz⟩ := clock44MiddlePhases ⟨D, by omega⟩ h11
    have hprice : max (2 ^ 33) (1048576 * triplingPositiveSmallPhaseBase 1 (clock44Index D - 1) + 1) * v ≤ b := by
      simpa only [triplingClockFortyFourShallowPrice, ite_eq_right hlate, ite_eq_right h22,
        ite_eq_right h14, ite_eq_right hhigh, ite_eq_right h10, ite_eq_left h13] using hbudget
    exact triplingAgreement_of_pricedPositiveLanding hp hW hv hunit' (Or.inr hR) hz
      (le_max_left _ _) ((Nat.lt_succ_self _).trans_le (le_max_right _ _)) hprice hbelow
  have h15 : 15 ≤ D := by omega
  have h19 : D ≤ 19 := by omega
  have hz : 4 < clock44Index D := by interval_cases D <;> decide
  have hprice : clock44NineWindowPrice (clock44Index D) * v ≤ b := by
    simpa only [triplingClockFortyFourShallowPrice, ite_eq_right hlate, ite_eq_right h22,
      ite_eq_right h14, ite_eq_right hhigh, ite_eq_right h10, ite_eq_right h13] using hbudget
  have h := clock44NineWindow hp hW hv (hrec (by omega)) hz hprice hbelow
  interval_cases D
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h.trans (clock44PureFromLanding hp (E := 6) (by decide) hv).symm

theorem triplingAgreement_of_clockFortyFourShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 2 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 44 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 44 * v by positivity)) hshape
  have hres18 : v % 18 = 11 :=
    triplingUpperCofactorResidue (m := 2) (r := 11) hDlo (by decide) hshape hv (by decide)
  have hres : v % 9 = 2 := by rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 18), hres18]
  have hrec (h : 9 ≤ D) : v % 1458 = 29 :=
    triplingUpperCofactorResidue (m := 6) (r := 29) (by omega) (by decide) hshape hv (by decide)
  have hwide (h : 20 ≤ D) : v % 39366 = 7319 :=
    triplingUpperCofactorResidue (m := 9) (r := 7319) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock44Label hp (shortcutFork_halvings d u)).trans
    (clock44Label hp (triplingClockFortyFourShallowLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 44) hphase hshape
  have hcmp := clock44Comparison hp hW hDlo hDhi hv hres hrec hwide
    (clock44ShallowPrice hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingPositive_fourBaseAdmissible
#print axioms triplingPositive_nextPure_fromFour
#print axioms triplingAgreement_of_discountedProtectedEntry
#print axioms triplingClockFortyFourShallowLanding
#print axioms triplingAgreement_of_clockFortyFourShallow

end CollatzConjecture
