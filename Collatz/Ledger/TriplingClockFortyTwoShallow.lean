import Collatz.Ledger.TriplingClockFortyThreeShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

private theorem clock42Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock42WeightLower {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) (b : ℕ) :
    b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)

private theorem clock42AffinePrice {a s B b v : ℕ} (hv : Odd v) (hcoef : a + s < B)
    (hprice : B * v ≤ b) : a + s * v < b := by
  have h : a + s * v ≤ (a + s) * v := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  exact h.trans_lt ((Nat.mul_lt_mul_of_pos_right hcoef hv.pos).trans_le hprice)

private theorem clock42PureFromLanding {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {E v : ℕ} (hE : 1 ≤ E) (hv : Odd v) : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
  simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using
    triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)

private theorem clock42LandingLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {R E v : ℕ} (hR : R = 1 ∨ R = 2) (hz : 4 ≤ triplingPositiveLandingPhaseIndex R E) (hv : Odd v) :
    P (R + 3 ^ E * v) ↔ P (triplingMixedPhaseLabel v
      (triplingPositiveLandingPhaseIndex R E / 2) (triplingPositiveLandingPhaseIndex R E % 2)) := by
  rcases hR with rfl | rfl
  · change 4 ≤ 2 * (E - 1) at hz
    change P (1 + 3 ^ E * v) ↔ P (triplingMixedPhaseLabel v ((2 * (E - 1)) / 2) ((2 * (E - 1)) % 2))
    rw [show (2 * (E - 1)) / 2 = E - 1 by omega, show (2 * (E - 1)) % 2 = 0 by omega]
    exact clock42PureFromLanding hp (by omega) hv
  · change 4 ≤ 2 * (E - 2) + 1 at hz
    change P (2 + 3 ^ E * v) ↔
      P (triplingMixedPhaseLabel v ((2 * (E - 2) + 1) / 2) ((2 * (E - 2) + 1) % 2))
    rw [show (2 * (E - 2) + 1) / 2 = E - 2 by omega, show (2 * (E - 2) + 1) % 2 = 1 by omega]
    simp only [triplingMixedPhaseLabel, ite_false, one_ne_zero, show E - 2 + 2 = E by omega]

def triplingPositiveFourWindowPrice (z : ℕ) : ℕ := triplingPositiveFourBase (z - 1) 1 + 1

private theorem clock42FourPriceMono {z z' : ℕ} (h : z ≤ z') :
    triplingPositiveFourWindowPrice z ≤ triplingPositiveFourWindowPrice z' := by
  have hp : (2 : ℕ) ^ (2 * (z - 1) + 2) ≤ 2 ^ (2 * (z' - 1) + 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _) _

/-- One numerical coefficient funds an entire pure-phase window whenever
the even helpers in that window avoid both ternary charges. -/
theorem triplingPositive_pureWindowFromFour {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v a z : ℕ} (ha : 4 ≤ a) (haz : a ≤ z) (hv : Odd v) (hunit : v % 3 = 2)
    (hguards : ∀ i, a ≤ i → i < z →
      triplingPositiveFourBase i v % 243 ≠ 1 ∧ triplingPositiveFourBase i v % 243 ≠ 226)
    (hbudget : triplingPositiveFourWindowPrice z * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ a * v) ↔ P (3 ^ z * v) := by
  have edge (i : ℕ) (hlo : a ≤ i) (hhi : i < z) : P (3 ^ i * v) ↔ P (3 ^ (i + 1) * v) := by
    let c := triplingPositiveFourBase i v
    have h16 : c % 16 = 4 := by
      obtain ⟨k, hk⟩ := (show (16 : ℕ) ∣ 2 ^ (2 * i + 2) from Nat.pow_dvd_pow 2 (by omega : 4 ≤ 2 * i + 2))
      dsimp only [c, triplingPositiveFourBase]
      rw [hk, mul_assoc]
      omega
    have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
    have hh := hguards i hlo hhi
    have hrank := triplingEvenHelper_weight_of_residues hW he (by omega) (by omega) hh.1 hh.2
    have hcoef : 4 + 2 ^ (2 * i + 2) * 3 < triplingPositiveFourWindowPrice z := by
      have hle := clock42FourPriceMono (z := i + 1) (z' := z) (by omega)
      have hlt : 4 + 2 ^ (2 * i + 2) * 3 < triplingPositiveFourWindowPrice (i + 1) := by
        simp [triplingPositiveFourWindowPrice, triplingPositiveFourBase]
      exact hlt.trans_le hle
    have hcost : c < b := by
      dsimp only [c, triplingPositiveFourBase]
      rw [← mul_assoc]
      exact clock42AffinePrice hv hcoef hbudget
    exact triplingPositive_nextPure_fromFour hp (by omega) hv hunit
      (hrank.le.trans_lt (hcost.trans_le (clock42WeightLower hW b))) hbelow
  have hpath (n : ℕ) (h : a + n ≤ z) : P (3 ^ a * v) ↔ P (3 ^ (a + n) * v) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.add_succ]; exact (ih (by omega)).trans (edge _ (by omega) (by omega))
  simpa only [Nat.add_sub_of_le haz] using hpath (z - a) (by omega)

/-- The references 6 and 53 switch parity, with an increase in index
exactly when the starting phase is mixed. -/
theorem triplingPositive_sixPhaseBridge {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b v i e : ℕ} (hi : 3 ≤ i) (he : e ≤ 1) (hv : Odd v)
    (hmod : (6 + 2 ^ (2 * i + 4 + e) * v) % 9 = 1)
    (hprice : W (6 + 2 ^ (2 * i + 4 + e) * v) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel v i e) ↔ P (triplingMixedPhaseLabel v (i + e) (1 - e)) := by
  exact triplingPositive_mixedAnchorBridge hp (A := 6) (H := 2 * i + 4 + e) (m := 0)
    (l := 6) (r := 9) (ol := 2) (or := 2) (kl := i - 1) (kr := i - 3 + e)
    (il := i) (ir := i + e) (el := e) (er := 1 - e) (by decide) hv he (by omega)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by simpa only [pow_zero, one_mul] using hmod) (by simpa only [pow_zero, one_mul] using hprice) hbelow

private theorem clock42FourGuards {v i : ℕ} (hlo : 4 ≤ i) (hhi : i ≤ 13) (hr : v % 81 = 35) :
    triplingPositiveFourBase i v % 243 ≠ 1 ∧ triplingPositiveFourBase i v % 243 ≠ 226 := by
  unfold triplingPositiveFourBase
  rw [← mul_assoc]
  interval_cases i <;> norm_num <;> omega

private def clock42HighPrice (j : ℕ) : ℕ := max (2 ^ 33) (triplingPositiveMixedProxy (max 14 j) 1 + 1)

private theorem clock42HighFromSeven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v j : ℕ} (hj : 10 ≤ j) (hv : Odd v) (hunit : v % 3 = 2) (hr : v % 81 = 35)
    (hprice : clock42HighPrice j * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingMixedPhaseLabel v j 1) := by
  have hraw : 2 ^ 33 * v ≤ b := (Nat.mul_le_mul_right v (le_max_left _ _)).trans hprice
  have hentry := triplingAgreement_of_pricedPositiveLanding hp hW (R := 1) (E := 8) (price := 2 ^ 33)
    hv (by rw [hunit]; decide) (Or.inl rfl) (by decide) (by decide) (by decide) hraw hbelow
  have h7 : P v ↔ P (3 ^ 7 * v) := hentry.trans (clock42PureFromLanding hp (E := 8) (by decide) hv)
  have hcost : triplingPositiveFourWindowPrice 14 ≤ 2 ^ 33 := by decide
  by_cases hs : j ≤ 13
  · have hz : triplingPositiveFourWindowPrice (j + 1) ≤ 2 ^ 33 :=
      (clock42FourPriceMono (by omega : j + 1 ≤ 14)).trans hcost
    have hphase := triplingPositive_pureWindowFromFour hp hW (a := 7) (z := j + 1)
      (by decide) (by omega) hv hunit (fun i hl hh => clock42FourGuards (by omega) (by omega) hr)
      ((Nat.mul_le_mul_right v hz).trans hraw) hbelow
    have hcoef : 19 + 2 ^ 14 * 3 ^ (j - 4) < 2 ^ 33 := by interval_cases j <;> decide
    have hlast : 19 + 2 ^ 14 * (3 ^ (j - 4) * v) < b := by
      rw [← mul_assoc]
      exact clock42AffinePrice hv hcoef hraw
    exact h7.trans (hphase.trans ((triplingPositive_nextFromMixedOfPrice hp hW (by omega : 8 ≤ j)
      hv hlast hbelow).symm))
  · have hz := triplingPositive_pureWindowFromFour hp hW (a := 7) (z := 14)
      (by decide) (by decide) hv hunit (fun i hl hh => clock42FourGuards (by omega) (by omega) hr)
      ((Nat.mul_le_mul_right v hcost).trans hraw) hbelow
    have hcoef : triplingPositiveMixedProxy (max 14 j) 1 < clock42HighPrice j :=
      (Nat.lt_succ_self _).trans_le (le_max_right _ _)
    have hlast : triplingPositiveMixedProxy (max 14 j) v < b := by
      unfold triplingPositiveMixedProxy at hcoef ⊢
      rw [mul_one] at hcoef
      rw [← mul_assoc]
      exact clock42AffinePrice hv hcoef hprice
    exact h7.trans (hz.trans (triplingPositive_protectedPhaseWindow hp hW (i := 14) (j := j)
      (e := 0) (f := 1) (by decide) (by omega) (by decide) (by decide) hv hlast hbelow))

private def clock42NineFamily : TriplingAffineCofactorFamily := ⟨4374, 845, 5 * 2 ^ 25, 1, 0, 9, 0⟩

private theorem clock42NineChecked :
    (⟨0, 0, [⟨27688959, 16, 1, 4, true, 0, 15, false⟩, ⟨121681, 5, 3, 0, true, 14, 3, true⟩,
      ⟨60841, 4, 3, 0, true, 5, 4, true⟩, ⟨30421, 3, 3, 0, true, 3, 2, true⟩], (3, 1)⟩ :
      TriplingAffineCofactorChart).checked clock42NineFamily = true := by decide

private def clock42NineWindowPrice (z : ℕ) : ℕ :=
  max (5 * 2 ^ 25) (1048576 * triplingPositiveSmallPhaseBase 1 (z - 1) + 1)

private theorem clock42NineWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v z : ℕ} (hv : Odd v) (hr : v % 4374 = 845) (hz : 4 < z)
    (hprice : clock42NineWindowPrice z * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingMixedPhaseLabel v (z / 2) (z % 2)) := by
  have hentry : (5 * 2 ^ 25) * v ≤ b := (Nat.mul_le_mul_right v (le_max_left _ _)).trans hprice
  have hnine : P v ↔ P (9 * v) := by
    simpa only [clock42NineFamily, one_mul, add_zero] using
      triplingAgreement_of_affineCofactorChart hp hW clock42NineChecked hr (Nat.mod_one _).symm hentry hbelow
  have hbase : triplingPositiveSmallPhaseBase v (z - 1) ≤ triplingPositiveSmallPhaseBase 1 (z - 1) * v := by
    unfold triplingPositiveSmallPhaseBase
    rw [mul_one, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add hv.pos le_rfl
  have hcost : 1048576 * triplingPositiveSmallPhaseBase v (z - 1) < W b := calc
    _ ≤ 1048576 * (triplingPositiveSmallPhaseBase 1 (z - 1) * v) := Nat.mul_le_mul_left _ hbase
    _ < b := by
      rw [← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right ((Nat.lt_succ_self _).trans_le (le_max_right _ _)) hv.pos).trans_le hprice
    _ ≤ W b := clock42WeightLower hW b
  exact hnine.trans (triplingPositive_smallPhaseCapWindow hp hW.2.1 hv (a := 4) (by decide) hz hcost hbelow)

private theorem clock42MixedSix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 243 = 116) (hprice : clock42NineWindowPrice 8 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ 7 * v) ↔ P (triplingMixedPhaseLabel v 6 1) := by
  let c := 6 + 2 ^ 17 * v
  have h16 : c % 16 = 6 := by dsimp [c]; omega
  have hm : c % 243 = 91 := by dsimp [c]; omega
  have hmod : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 243), hm]
  have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have hl := triplingEvenHelper_weight_of_residues hW he (by omega) (by omega)
    (by rw [hm]; decide) (by rw [hm]; decide)
  have hcost : c < b := clock42AffinePrice hv (by decide : 6 + 2 ^ 17 < clock42NineWindowPrice 8) hprice
  have h := triplingPositive_sixPhaseBridge hp (i := 6) (e := 1) (by decide) (by decide)
    hv hmod (hl.le.trans_lt (hcost.trans_le (clock42WeightLower hW b))) hbelow
  exact h.symm

private def clock42MixedOneFamily : TriplingAffineCofactorFamily := ⟨486, 359, 2 ^ 29, 1, 0, 27, 2⟩
private def clock42PlusFourFamily : TriplingAffineCofactorFamily := ⟨486, 359, 2 ^ 26, 1, 0, 9, 4⟩

private theorem clock42MixedOneChecked :
    (⟨0, 0, [⟨1103796, 11, 0, 2, false, 1, 11, true⟩, ⟨12934, 3, 1, 0, false, 11, 3, true⟩,
      ⟨34489, 6, 0, 0, false, 3, 6, true⟩, ⟨1103058, 11, 0, 4, false, 6, 11, true⟩], (11, 1)⟩ :
      TriplingAffineCofactorChart).checked clock42MixedOneFamily = true := by decide

private theorem clock42PlusFourChecked :
    (⟨0, 0, [⟨551934, 10, 0, 4, true, 1, 10, true⟩], (10, 1)⟩ :
      TriplingAffineCofactorChart).checked clock42PlusFourFamily = true := by decide

private theorem clock42PlusFortySixChecked :
    earlySignedCheck ⟨2 ^ 24 * 845, 2 ^ 24 * 4374⟩ (triplingDividedCofactorArm 845 4374 1 46 81)
      0 (4, 1) (triplingDividedCofactorArm 845 4374 1 0 1)
      [⟨36054, 8, 0, 2, true, 1, 8, true⟩, ⟨9018, 6, 0, 3, true, 8, 6, true⟩,
       ⟨2268, 4, 0, 4, true, 6, 4, true⟩] = true := by decide

private theorem clock42PlusSixteenChecked :
    earlySignedCheck ⟨2 ^ 24 * 88325, 2 ^ 24 * 118098⟩ (triplingDividedCofactorArm 88325 118098 1 16 3)
      0 (13, 1) (triplingDividedCofactorArm 88325 118098 1 46 81)
      [⟨558336, 10, 0, 1, false, 1, 10, true⟩, ⟨35733474, 16, 0, 4, true, 10, 16, true⟩,
       ⟨558342, 10, 0, 2, true, 16, 10, true⟩, ⟨4466916, 13, 0, 2, true, 10, 13, true⟩] = true := by decide

private theorem clock42PlusHundredEighteenChecked :
    earlySignedCheck ⟨2 ^ 24 * 9593, 2 ^ 24 * 13122⟩ (triplingDividedCofactorArm 9593 13122 1 118 9)
      0 (8, 1) (triplingDividedCofactorArm 9593 13122 1 46 81)
      [⟨4296, 3, 0, 1, false, 1, 3, true⟩, ⟨274914, 9, 0, 4, true, 3, 9, true⟩,
       ⟨4302, 3, 0, 2, true, 9, 3, true⟩, ⟨137862, 8, 0, 4, true, 3, 8, true⟩] = true := by decide

def triplingClockFortyTwoShallowOffset (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 46 else
    if D = 23 ∨ D = 24 then 16 else
      if D = 25 then 118 else if D = 22 then 4 else 1 + (42 - triplingUpperHalvingClock D) % 2

def triplingClockFortyTwoShallowExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25 then 0 else
    triplingUpperHalvingExcess D + (42 - triplingUpperHalvingClock D + 1) / 2

private def clock42DenominatorExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 4 else if D = 23 ∨ D = 24 then 1 else if D = 25 then 2 else 0

def triplingClockFortyTwoShallowDivisor (D : ℕ) : ℕ := 3 ^ clock42DenominatorExponent D

private def clock42Index (D : ℕ) : ℕ :=
  triplingPositiveLandingPhaseIndex (triplingClockFortyTwoShallowOffset D)
    (triplingClockFortyTwoShallowExponent D)

def triplingClockFortyTwoShallowPrice (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25 then 2 ^ 24 else
    if D = 22 then 2 ^ 26 else
      if D = 15 then 2 ^ 29 else
        if D ≤ 4 then triplingPositiveDiscountedEntryPrice (clock42Index D / 2) else
          if D ≤ 10 then clock42HighPrice (clock42Index D / 2) else
            if D = 13 ∨ D = 14 then clock42NineWindowPrice 8 else clock42NineWindowPrice (clock42Index D)

private theorem clock42Reference : ∀ D : Fin 26, 2 ≤ D.val →
    clock42DenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 42 (clock42DenominatorExponent D.val)
        (triplingClockFortyTwoShallowExponent D.val) (triplingClockFortyTwoShallowOffset D.val) 1 := by decide

theorem triplingClockFortyTwoShallowLanding {D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 42 * v) :
    shortcutStep^[42] u = (triplingClockFortyTwoShallowOffset D +
      3 ^ triplingClockFortyTwoShallowExponent D * v) / triplingClockFortyTwoShallowDivisor D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (42 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock42Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [triplingClockFortyTwoShallowDivisor, ← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock42BudgetCheck : ∀ D : Fin 26, 2 ≤ D.val →
    3 ^ D.val * triplingClockFortyTwoShallowPrice D.val ≤ 2 ^ (D.val - 3 + 42) := by decide

private theorem clock42ShallowPrice {d D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 42 * v) :
    triplingClockFortyTwoShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock42BudgetCheck ⟨D, by omega⟩ hmin
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D - 3 + 42 ≤ d + 42))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 42) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock42HighPhases : ∀ D : Fin 11, 2 ≤ D.val →
    triplingClockFortyTwoShallowOffset D.val = 2 ∧ 10 ≤ triplingClockFortyTwoShallowExponent D.val - 2 ∧
      (D.val ≤ 4 → 13 ≤ triplingClockFortyTwoShallowExponent D.val - 2) := by decide

private theorem clock42MiddlePhases : ∀ D : Fin 20, 11 ≤ D.val → D.val ≠ 15 →
    (triplingClockFortyTwoShallowOffset D.val = 1 ∨ triplingClockFortyTwoShallowOffset D.val = 2) ∧
      4 < clock42Index D.val := by decide

private theorem clock42Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (hres : v % 9 = 8)
    (hsmall : 5 ≤ D → v % 486 = 359) (hrec : 11 ≤ D → v % 4374 = 845)
    (hwide : 23 ≤ D → v % 118098 = 88325) (h25res : D = 25 → v % 13122 = 9593)
    (hbudget : triplingClockFortyTwoShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((triplingClockFortyTwoShallowOffset D + 3 ^ triplingClockFortyTwoShallowExponent D * v) /
      triplingClockFortyTwoShallowDivisor D) := by
  by_cases hlate : D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25
  · have hprice : 2 ^ 24 * v ≤ b := by
      simpa only [triplingClockFortyTwoShallowPrice, ite_eq_left hlate] using hbudget
    have hfirst : P v ↔ P ((46 + v) / 81) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW
          (by decide) (by decide) (by decide) (by decide) clock42PlusFortySixChecked (hrec (by omega)) hprice hbelow
    have hsecond (h : 23 ≤ D) : P v ↔ P ((16 + v) / 3) := by
      have hh := triplingAgreement_of_dividedAffineCofactorPath hp hW
        (by decide) (by decide) (by decide) (by decide) clock42PlusSixteenChecked (hwide h) hprice hbelow
      exact hfirst.trans (by simpa only [one_mul, Nat.add_comm] using hh)
    have hlast (h : D = 25) : P v ↔ P ((118 + v) / 9) := by
      have hh := triplingAgreement_of_dividedAffineCofactorPath hp hW
        (by decide) (by decide) (by decide) (by decide) clock42PlusHundredEighteenChecked (h25res h) hprice hbelow
      exact hfirst.trans (by simpa only [one_mul, Nat.add_comm] using hh)
    rcases hlate with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [triplingClockFortyTwoShallowOffset, triplingClockFortyTwoShallowExponent,
        triplingClockFortyTwoShallowDivisor, clock42DenominatorExponent]
    all_goals first | exact hfirst | exact hsecond (by decide) | exact hlast rfl
  have hn1 : ¬ (D = 20 ∨ D = 21) := by tauto
  have hn2 : ¬ (D = 23 ∨ D = 24) := by tauto
  have hn3 : D ≠ 25 := by tauto
  simp only [triplingClockFortyTwoShallowDivisor, clock42DenominatorExponent, ite_eq_right hn1,
    ite_eq_right hn2, ite_eq_right hn3, pow_zero, Nat.div_one]
  have hunit : v % 3 = 2 := by rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 9), hres]
  have h81 (h : 5 ≤ D) : v % 81 = 35 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 81 ∣ 486), hsmall h]
  have h243 (h : 5 ≤ D) : v % 243 = 116 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 243 ∣ 486), hsmall h]
  by_cases h22 : D = 22
  · subst D
    norm_num [triplingClockFortyTwoShallowOffset, triplingClockFortyTwoShallowExponent,
      triplingUpperHalvingClock, triplingUpperHalvingExcess]
    simpa only [clock42PlusFourFamily, one_mul, add_zero, Nat.add_comm] using
      triplingAgreement_of_affineCofactorChart hp hW clock42PlusFourChecked
        (hsmall (by decide)) (Nat.mod_one _).symm hbudget hbelow
  by_cases h15 : D = 15
  · subst D
    norm_num [triplingClockFortyTwoShallowOffset, triplingClockFortyTwoShallowExponent,
      triplingUpperHalvingClock, triplingUpperHalvingExcess]
    simpa only [clock42MixedOneFamily, one_mul, add_zero, Nat.add_comm] using
      triplingAgreement_of_affineCofactorChart hp hW clock42MixedOneChecked
        (hsmall (by decide)) (Nat.mod_one _).symm hbudget hbelow
  by_cases hhigh : D ≤ 10
  · obtain ⟨hR, hj, hJ⟩ := clock42HighPhases ⟨D, by omega⟩ hlo
    change triplingClockFortyTwoShallowOffset D = 2 at hR
    let E := triplingClockFortyTwoShallowExponent D
    change 10 ≤ E - 2 at hj
    change D ≤ 4 → 13 ≤ E - 2 at hJ
    have hi : clock42Index D / 2 = E - 2 := by
      simp only [clock42Index, triplingPositiveLandingPhaseIndex, hR,
        show (2 : ℕ) ≠ 1 by decide, ite_false, E]
      omega
    have heq : E - 2 + 2 = E := by omega
    rw [hR]
    change P v ↔ P (2 + 3 ^ E * v)
    by_cases h4 : D ≤ 4
    · have hprice : triplingPositiveDiscountedEntryPrice (E - 2) * v ≤ b := by
        rw [← hi]
        simpa only [triplingClockFortyTwoShallowPrice, ite_eq_right hlate, ite_eq_right h22,
          ite_eq_right h15, ite_eq_left h4] using hbudget
      have h := triplingAgreement_of_discountedProtectedEntry hp hW (hJ h4) (by decide : (1 : ℕ) ≤ 1)
        hv (by rw [hunit]; decide) (by rw [hres]; decide) (by rw [hres]; decide) hprice hbelow
      simpa only [triplingMixedPhaseLabel, one_ne_zero, ite_false, heq] using h
    · have hprice : clock42HighPrice (E - 2) * v ≤ b := by
        rw [← hi]
        simpa only [triplingClockFortyTwoShallowPrice, ite_eq_right hlate, ite_eq_right h22,
          ite_eq_right h15, ite_eq_right h4, ite_eq_left hhigh] using hbudget
      have h := clock42HighFromSeven hp hW hj hv hunit (h81 (by omega)) hprice hbelow
      simpa only [triplingMixedPhaseLabel, one_ne_zero, ite_false, heq] using h
  have h4 : ¬ D ≤ 4 := by omega
  have h11 : 11 ≤ D := by omega
  by_cases hspecial : D = 13 ∨ D = 14
  · have hprice : clock42NineWindowPrice 8 * v ≤ b := by
      simpa only [triplingClockFortyTwoShallowPrice, ite_eq_right hlate, ite_eq_right h22,
        ite_eq_right h15, ite_eq_right h4, ite_eq_right hhigh, ite_eq_left hspecial] using hbudget
    have hstart : P v ↔ P (3 ^ 4 * v) :=
      clock42NineWindow hp hW hv (hrec h11) (z := 8) (by decide) hprice hbelow
    have hraw : triplingPositiveFourWindowPrice 7 * v ≤ b :=
      (Nat.mul_le_mul_right v (by decide : triplingPositiveFourWindowPrice 7 ≤ clock42NineWindowPrice 8)).trans hprice
    have h7 := hstart.trans (triplingPositive_pureWindowFromFour hp hW (a := 4) (z := 7)
      (by decide) (by decide) hv hunit
      (fun i hl hh => clock42FourGuards hl (by omega) (h81 (by omega))) hraw hbelow)
    rcases hspecial with rfl | rfl
    · exact h7.trans (clock42MixedSix hp hW hv (h243 (by decide)) hprice hbelow)
    · exact h7.trans (clock42PureFromLanding hp (E := 8) (by decide) hv).symm
  have h19 : D ≤ 19 := by omega
  obtain ⟨hR, hz⟩ := clock42MiddlePhases ⟨D, by omega⟩ h11 h15
  change triplingClockFortyTwoShallowOffset D = 1 ∨ triplingClockFortyTwoShallowOffset D = 2 at hR
  change 4 < clock42Index D at hz
  have hprice : clock42NineWindowPrice (clock42Index D) * v ≤ b := by
    simpa only [triplingClockFortyTwoShallowPrice, ite_eq_right hlate, ite_eq_right h22,
      ite_eq_right h15, ite_eq_right h4, ite_eq_right hhigh, ite_eq_right hspecial] using hbudget
  exact (clock42NineWindow hp hW hv (hrec h11) hz hprice hbelow).trans
    (clock42LandingLabel hp hR (le_of_lt hz) hv).symm

theorem triplingAgreement_of_clockFortyTwoShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 2 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 42 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 42 * v by positivity)) hshape
  have hres18 : v % 18 = 17 :=
    triplingUpperCofactorResidue (m := 2) (r := 17) hDlo (by decide) hshape hv (by decide)
  have hres : v % 9 = 8 := by rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 18), hres18]
  have hsmall (h : 5 ≤ D) : v % 486 = 359 :=
    triplingUpperCofactorResidue (m := 5) (r := 359) h (by decide) hshape hv (by decide)
  have hrec (h : 11 ≤ D) : v % 4374 = 845 :=
    triplingUpperCofactorResidue (m := 7) (r := 845) (by omega) (by decide) hshape hv (by decide)
  have hwide (h : 23 ≤ D) : v % 118098 = 88325 :=
    triplingUpperCofactorResidue (m := 10) (r := 88325) (by omega) (by decide) hshape hv (by decide)
  have h25res (h : D = 25) : v % 13122 = 9593 :=
    triplingUpperCofactorResidue (m := 8) (r := 9593) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock42Label hp (shortcutFork_halvings d u)).trans
    (clock42Label hp (triplingClockFortyTwoShallowLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 42) hphase hshape
  have hcmp := clock42Comparison hp hW hDlo hDhi hv hres hsmall hrec hwide h25res
    (clock42ShallowPrice hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingPositive_pureWindowFromFour
#print axioms triplingPositive_sixPhaseBridge
#print axioms triplingClockFortyTwoShallowLanding
#print axioms triplingAgreement_of_clockFortyTwoShallow

end CollatzConjecture
