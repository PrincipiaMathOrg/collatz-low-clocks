import Collatz.Ledger.TriplingClockFortyTwoShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 750000

private theorem clock41Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock41WeightLower {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) (b : ℕ) :
    b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)

private theorem clock41AffinePrice {a s B b v : ℕ} (hv : Odd v) (hcoef : a + s < B)
    (hprice : B * v ≤ b) : a + s * v < b := by
  have h : a + s * v ≤ (a + s) * v := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  exact h.trans_lt ((Nat.mul_lt_mul_of_pos_right hcoef hv.pos).trans_le hprice)

private theorem clock41PureFromLanding {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {E v : ℕ} (hE : 1 ≤ E) (hv : Odd v) : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
  simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using
    triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)

def triplingPositivePhasedFourWindowPrice (z e : ℕ) : ℕ := triplingPositivePhasedFourBase (z - 1) e 1 + 1

/-- The same-parity reference-4 window has a single numerical price for
both the pure and mixed cases. -/
theorem triplingPositive_phaseWindowFromFour {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v a z e : ℕ} (ha : 4 ≤ a) (haz : a ≤ z) (he : e ≤ 1) (hv : Odd v)
    (hunit : (2 ^ e * v) % 3 = 2) (hguards : ∀ i, a ≤ i → i < z →
      triplingPositivePhasedFourBase i e v % 243 ≠ 1 ∧ triplingPositivePhasedFourBase i e v % 243 ≠ 226)
    (hbudget : triplingPositivePhasedFourWindowPrice z e * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel v a e) ↔ P (triplingMixedPhaseLabel v z e) := by
  have edge (i : ℕ) (hlo : a ≤ i) (hhi : i < z) :
      P (triplingMixedPhaseLabel v i e) ↔ P (triplingMixedPhaseLabel v (i + 1) e) := by
    let c := triplingPositivePhasedFourBase i e v
    have h16 : c % 16 = 4 := by
      obtain ⟨k, hk⟩ := (show (16 : ℕ) ∣ 2 ^ (2 * i + 2 + e) from
        Nat.pow_dvd_pow 2 (by omega : 4 ≤ 2 * i + 2 + e))
      dsimp only [c, triplingPositivePhasedFourBase]
      rw [hk, mul_assoc]
      omega
    have hev : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
    have hh := hguards i hlo hhi
    have hrank := triplingEvenHelper_weight_of_residues hW hev (by omega) (by omega) hh.1 hh.2
    have hcoef : 4 + 2 ^ (2 * i + 2 + e) * 3 < triplingPositivePhasedFourWindowPrice z e := by
      have hpow : (2 : ℕ) ^ (2 * i + 2 + e) ≤ 2 ^ (2 * (z - 1) + 2 + e) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      unfold triplingPositivePhasedFourWindowPrice triplingPositivePhasedFourBase
      rw [mul_one]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right 3 hpow) 4).trans_lt (Nat.lt_succ_self _)
    have hcost : c < b := by
      dsimp only [c, triplingPositivePhasedFourBase]
      rw [← mul_assoc]
      exact clock41AffinePrice hv hcoef hbudget
    exact triplingPositive_nextPhase_fromFour hp (by omega) he hv hunit
      (hrank.le.trans_lt (hcost.trans_le (clock41WeightLower hW b))) hbelow
  have hpath (n : ℕ) (h : a + n ≤ z) :
      P (triplingMixedPhaseLabel v a e) ↔ P (triplingMixedPhaseLabel v (a + n) e) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.add_succ]; exact (ih (by omega)).trans (edge _ (by omega) (by omega))
  simpa only [Nat.add_sub_of_le haz] using hpath (z - a) (by omega)

private theorem clock41FourGuards {v i : ℕ} (hlo : 4 ≤ i) (hhi : i ≤ 13) (hr : v % 81 = 70) :
    triplingPositivePhasedFourBase i 1 v % 243 ≠ 1 ∧ triplingPositivePhasedFourBase i 1 v % 243 ≠ 226 := by
  unfold triplingPositivePhasedFourBase
  rw [← mul_assoc]
  interval_cases i <;> norm_num <;> omega

private theorem clock41Six {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v i m r : ℕ} (hlo : 3 ≤ i) (hhi : i ≤ 9) (hv : Odd v)
    (h9 : 9 ∣ m) (h243 : m ∣ 243) (hm : (6 + 2 ^ (2 * i + 4) * v) % m = r)
    (hr1 : r ≠ 1 % m) (hr17 : r ≠ 226 % m) (hr9 : r % 9 = 1)
    (hraw : 2 ^ 24 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ i * v) ↔ P (triplingMixedPhaseLabel v i 1) := by
  let c := 6 + 2 ^ (2 * i + 4) * v
  have h16 : c % 16 = 6 := by
    obtain ⟨k, hk⟩ := (show (16 : ℕ) ∣ 2 ^ (2 * i + 4) from
      Nat.pow_dvd_pow 2 (by omega : 4 ≤ 2 * i + 4))
    dsimp only [c]
    rw [hk, mul_assoc]
    omega
  have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have hmod : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c h9, hm, hr9]
  have avoid (s : ℕ) (h : r ≠ s % m) : c % 243 ≠ s := by
    intro heq
    apply h
    rw [← heq, Nat.mod_mod_of_dvd c h243, hm]
  have hl := triplingEvenHelper_weight_of_residues hW he (by omega) (by omega) (avoid 1 hr1) (avoid 226 hr17)
  have hcoef : 6 + 2 ^ (2 * i + 4) < 2 ^ 24 := by interval_cases i <;> decide
  have hc := clock41AffinePrice hv hcoef hraw
  exact triplingPositive_mixedFromSix hp hlo hv hmod
    (hl.le.trans_lt (hc.trans_le (clock41WeightLower hW b))) hbelow

private theorem clock41SixAtSix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 81 = 70) (hraw : 2 ^ 24 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ 6 * v) ↔ P (triplingMixedPhaseLabel v 6 1) := by
  have hm : (6 + 2 ^ 16 * v) % 81 = 10 := by omega
  exact clock41Six hp hW (i := 6) (by decide) (by decide) hv (by decide) (by decide) hm
    (by decide) (by decide) (by decide) hraw hbelow

private theorem clock41NextFromMixed {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v B i : ℕ} (hi : 8 ≤ i) (hv : Odd v) (hcoef : 19 + 2 ^ 14 * 3 ^ (i - 4) < B)
    (hprice : B * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel v i 1) ↔ P (3 ^ (i + 1) * v) := by
  have hc : 19 + 2 ^ 14 * (3 ^ (i - 4) * v) < b := by
    rw [← mul_assoc]
    exact clock41AffinePrice hv hcoef hprice
  exact triplingPositive_nextFromMixedOfPrice hp hW hi hv hc hbelow

private def clock41ThirdPrice : ℕ :=
  max (triplingPositiveBeforePurePrice 9) (triplingPositiveMixedProxy 16 1 + 1)

private theorem clock41Third {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 27 = 16) (hr9 : v % 9 = 7)
    (hprice : clock41ThirdPrice * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ 17 * v) := by
  have h24 : 2 ^ 24 * v ≤ b :=
    (Nat.mul_le_mul_right v (by decide : 2 ^ 24 ≤ clock41ThirdPrice)).trans hprice
  have hunit : v % 3 ≠ 0 := by rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 9), hr9]; decide
  have hstart := triplingAgreement_of_mixedEntryBeforePure hp hW (p := 9) (by decide) hv hunit
    ((Nat.mul_le_mul_right v (le_max_left _ _)).trans hprice) hbelow
  have hm : (6 + 2 ^ 22 * v) % 27 = 19 := by omega
  have hm9 := clock41Six hp hW (i := 9) (by decide) (by decide) hv (by decide) (by decide) hm
    (by decide) (by decide) (by decide) h24 hbelow
  have h10 := clock41NextFromMixed hp hW (i := 9) (by decide) hv (by decide) hprice hbelow
  have hstep (i : ℕ) (hi : 10 ≤ i) (hj : i ≤ 12) : P (3 ^ i * v) ↔ P (3 ^ (i + 2) * v) := by
    have hc : triplingPositiveTwoIndexBase i v < b := by
      unfold triplingPositiveTwoIndexBase
      rw [← mul_assoc]
      exact clock41AffinePrice hv (by interval_cases i <;> decide) hprice
    exact triplingPositive_twoIndexBridge_of_modNine hp hW hi hj hv
      (by rw [hr9]; decide) (by rw [hr9]; decide) hc hbelow
  have hc : triplingPositiveMixedProxy (max 14 16) v < b := by
    unfold triplingPositiveMixedProxy
    rw [← mul_assoc]
    exact clock41AffinePrice hv (by decide) hprice
  have h16 := triplingPositive_protectedPhaseWindow hp hW (i := 14) (j := 16) (e := 0) (f := 1)
    (by decide) (by decide) (by decide) (by decide) hv hc hbelow
  have h17 := clock41NextFromMixed hp hW (i := 16) (by decide) hv (by decide) hprice hbelow
  exact hstart.trans (hm9.trans (h10.trans ((hstep 10 (by decide) (by decide)).trans
    ((hstep 12 (by decide) (by decide)).trans (h16.trans h17)))))

private def clock41NinePrice : ℕ := 7 * 2 ^ 24
private def clock41NineFamily : TriplingAffineCofactorFamily := ⟨1458, 961, clock41NinePrice, 1, 0, 9, 0⟩
private def clock41FourthFamily : TriplingAffineCofactorFamily := ⟨1458, 961, 11 * 2 ^ 24, 1, 0, 81, 0⟩
private def clock41ThreeFamily : TriplingAffineCofactorFamily := ⟨486, 475, 2 ^ 29, 1, 0, 3, 0⟩
private def clock41PlusEightFamily : TriplingAffineCofactorFamily := ⟨1458, 961, 2 ^ 25, 1, 0, 9, 8⟩

private def clock41NinePrefix : List EarlySignedStep :=
  [⟨61506, 7, 0, 3, true, 1, 7, true⟩, ⟨7872552, 14, 0, 4, false, 7, 14, true⟩]

private theorem clock41NineChecked :
    (⟨0, 0, clock41NinePrefix ++ [⟨1968139, 12, 0, 0, true, 14, 12, false⟩,
      ⟨984072, 11, 0, 1, true, 12, 11, false⟩], (11, 1)⟩ :
      TriplingAffineCofactorChart).checked clock41NineFamily = true := by decide

private theorem clock41FourthChecked :
    (⟨0, 0, clock41NinePrefix ++ [⟨31490184, 16, 0, 1, false, 14, 16, false⟩,
      ⟨62980365, 17, 0, 1, false, 16, 17, false⟩], (17, 1)⟩ :
      TriplingAffineCofactorChart).checked clock41FourthFamily = true := by decide

private theorem clock41ThreeChecked :
    (⟨0, 0, [⟨729756, 10, 0, 3, false, 1, 10, true⟩,
      ⟨5837913, 13, 0, 4, false, 10, 13, true⟩], (13, 1)⟩ :
      TriplingAffineCofactorChart).checked clock41ThreeFamily = true := by decide

private theorem clock41PlusEightChecked :
    (⟨0, 0, [⟨61506, 7, 0, 3, true, 1, 7, true⟩, ⟨985050, 11, 0, 2, false, 7, 11, false⟩,
      ⟨3940011, 13, 0, 2, true, 11, 13, false⟩, ⟨1970020, 12, 0, 0, true, 13, 12, false⟩], (12, 1)⟩ :
      TriplingAffineCofactorChart).checked clock41PlusEightFamily = true := by decide

private theorem clock41Nine {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 961) (hprice : clock41NinePrice * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (9 * v) := by
  simpa only [clock41NineFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock41NineChecked hr (Nat.mod_one _).symm hprice hbelow

private def clock41CapPrice (z : ℕ) : ℕ := 1048576 * triplingPositiveSmallPhaseBase 1 (z - 1) + 1
private def clock41NineWindowPrice (z : ℕ) : ℕ := max clock41NinePrice (clock41CapPrice z)

private theorem clock41WindowFromNine {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v z : ℕ} (hv : Odd v) (h9 : P v ↔ P (9 * v)) (hz : 4 < z)
    (hprice : clock41CapPrice z * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingMixedPhaseLabel v (z / 2) (z % 2)) := by
  have hbase : triplingPositiveSmallPhaseBase v (z - 1) ≤ triplingPositiveSmallPhaseBase 1 (z - 1) * v := by
    unfold triplingPositiveSmallPhaseBase
    rw [mul_one, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add hv.pos le_rfl
  have hcost : 1048576 * triplingPositiveSmallPhaseBase v (z - 1) < W b := calc
    _ ≤ 1048576 * (triplingPositiveSmallPhaseBase 1 (z - 1) * v) := Nat.mul_le_mul_left _ hbase
    _ < b := by
      rw [← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hv.pos).trans_le hprice
    _ ≤ W b := clock41WeightLower hW b
  exact h9.trans (triplingPositive_smallPhaseCapWindow hp hW.2.1 hv (a := 4) (by decide) hz hcost hbelow)

private theorem clock41NineWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v z : ℕ} (hv : Odd v) (hr : v % 1458 = 961) (hz : 4 < z)
    (hprice : clock41NineWindowPrice z * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingMixedPhaseLabel v (z / 2) (z % 2)) :=
  clock41WindowFromNine hp hW hv
    (clock41Nine hp hW hr ((Nat.mul_le_mul_right v (le_max_left _ _)).trans hprice) hbelow) hz
    ((Nat.mul_le_mul_right v (le_max_right _ _)).trans hprice) hbelow

private theorem clock41HighFromNine {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v j : ℕ} (hj : 10 ≤ j) (hmax : j ≤ 15) (hv : Odd v) (hunit : v % 3 = 1) (hr : v % 81 = 70)
    (h9 : P v ↔ P (9 * v)) (hprice : 2 ^ 31 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ j * v) := by
  have hcap : clock41CapPrice 12 * v ≤ b :=
    (Nat.mul_le_mul_right v (by decide : clock41CapPrice 12 ≤ 2 ^ 31)).trans hprice
  have h6 : P v ↔ P (3 ^ 6 * v) := clock41WindowFromNine hp hW hv h9 (z := 12) (by decide) hcap hbelow
  have h24 : 2 ^ 24 * v ≤ b := (Nat.mul_le_mul_right v (by decide : 2 ^ 24 ≤ 2 ^ 31)).trans hprice
  have hm6 := clock41SixAtSix hp hW hv hr h24 hbelow
  have he : (2 ^ 1 * v) % 3 = 2 := by rw [Nat.mul_mod, hunit]; decide
  have hcoef : triplingPositivePhasedFourWindowPrice (j - 1) 1 ≤ 2 ^ 31 := by
    interval_cases j <;> decide
  have hm := triplingPositive_phaseWindowFromFour hp hW (a := 6) (z := j - 1) (e := 1)
    (by decide) (by omega) (by decide) hv he
    (fun i hl hh => clock41FourGuards (by omega) (by omega) hr)
    ((Nat.mul_le_mul_right v hcoef).trans hprice) hbelow
  have hlastCoef : 19 + 2 ^ 14 * 3 ^ (j - 1 - 4) < 2 ^ 31 := by interval_cases j <;> decide
  have hlast := clock41NextFromMixed hp hW (i := j - 1) (by omega) hv hlastCoef hprice hbelow
  rw [show j - 1 + 1 = j by omega] at hlast
  exact h6.trans (hm6.trans (hm.trans hlast))

private theorem clock41MiddleMixedSix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hunit : v % 3 = 1) (hr : v % 81 = 70) (h9 : v % 1458 = 961)
    (hprice : clock41NineWindowPrice 9 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingMixedPhaseLabel v 6 1) := by
  have h4 := clock41NineWindow hp hW hv h9 (z := 9) (by decide) hprice hbelow
  have he : (2 ^ 1 * v) % 3 = 2 := by rw [Nat.mul_mod, hunit]; decide
  exact h4.trans (triplingPositive_phaseWindowFromFour hp hW (a := 4) (z := 6) (e := 1)
    (by decide) (by decide) (by decide) hv he (fun i hl hh => clock41FourGuards hl (by omega) hr)
    ((Nat.mul_le_mul_right v (by decide : triplingPositivePhasedFourWindowPrice 6 1 ≤ clock41NineWindowPrice 9)).trans
      hprice) hbelow)

private theorem clock41PlusElevenChecked :
    earlySignedCheck ⟨2 ^ 23 * 3877, 2 ^ 23 * 4374⟩ (triplingDividedCofactorArm 3877 4374 1 11 243)
      0 (3, 1) (triplingDividedCofactorArm 3877 4374 1 0 1)
      [⟨82710, 7, 0, 2, true, 1, 7, true⟩, ⟨20682, 5, 0, 3, true, 7, 5, true⟩,
       ⟨5184, 3, 0, 4, true, 5, 3, true⟩] = true := by decide

private theorem clock41PlusTwentyNineChecked :
    earlySignedCheck ⟨2 ^ 23 * 117601, 2 ^ 23 * 118098⟩ (triplingDividedCofactorArm 117601 118098 1 29 9)
      0 (2, 1) (triplingDividedCofactorArm 117601 118098 1 11 243)
      [⟨371712, 9, 0, 1, false, 1, 9, true⟩, ⟨23789538, 15, 0, 4, true, 9, 15, true⟩,
       ⟨371718, 9, 0, 2, true, 15, 9, true⟩, ⟨8713, 2, 1, 0, true, 9, 2, true⟩] = true := by decide

private theorem clock41PlusTwoTwentySevenChecked :
    earlySignedCheck ⟨2 ^ 23 * 353797, 2 ^ 23 * 354294⟩ (triplingDividedCofactorArm 353797 354294 1 227 27)
      0 (13, 1) (triplingDividedCofactorArm 353797 354294 1 11 243)
      [⟨1490886, 11, 0, 4, true, 1, 11, true⟩, ⟨139816, 6, 1, 0, false, 11, 6, true⟩,
       ⟨23861898, 15, 0, 3, true, 6, 15, true⟩, ⟨5965488, 13, 0, 4, true, 15, 13, true⟩] = true := by decide

def triplingClockFortyOneShallowOffset (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 11 else
    if D = 23 ∨ D = 24 then 29 else
      if D = 25 then 227 else if D = 22 then 8 else
        if D = 19 then 2 else 1 + (41 - triplingUpperHalvingClock D) % 2

def triplingClockFortyOneShallowExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25 then 0 else
    triplingUpperHalvingExcess D + (41 - triplingUpperHalvingClock D + 1) / 2

private def clock41DenominatorExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 5 else if D = 23 ∨ D = 24 then 2 else if D = 25 then 3 else 0

def triplingClockFortyOneShallowDivisor (D : ℕ) : ℕ := 3 ^ clock41DenominatorExponent D

private def clock41Index (D : ℕ) : ℕ :=
  triplingPositiveLandingPhaseIndex (triplingClockFortyOneShallowOffset D)
    (triplingClockFortyOneShallowExponent D)

def triplingClockFortyOneShallowPrice (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25 then 2 ^ 23 else
    if D = 22 then 2 ^ 25 else
      if D = 2 then triplingPositiveDiscountedPurePrice 18 else
        if D = 3 then clock41ThirdPrice else
          if D ≤ 5 then 2 ^ 33 else if D ≤ 10 then 2 ^ 31 else
            if D = 13 ∨ D = 14 then clock41NineWindowPrice 9 else
              if D = 15 then 2 ^ 29 else if D = 18 then 11 * 2 ^ 24 else
                if D = 19 then clock41NineWindowPrice 6 else clock41NineWindowPrice (clock41Index D)

private theorem clock41Reference : ∀ D : Fin 26, 2 ≤ D.val →
    clock41DenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 41 (clock41DenominatorExponent D.val)
        (triplingClockFortyOneShallowExponent D.val) (triplingClockFortyOneShallowOffset D.val) 1 := by decide

theorem triplingClockFortyOneShallowLanding {D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 41 * v) :
    shortcutStep^[41] u = (triplingClockFortyOneShallowOffset D +
      3 ^ triplingClockFortyOneShallowExponent D * v) / triplingClockFortyOneShallowDivisor D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (41 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock41Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [triplingClockFortyOneShallowDivisor, ← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock41BudgetCheck : ∀ D : Fin 26, 2 ≤ D.val →
    3 ^ D.val * triplingClockFortyOneShallowPrice D.val ≤ 2 ^ (D.val - 3 + 41) := by decide

private theorem clock41ShallowPrice {d D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 41 * v) :
    triplingClockFortyOneShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock41BudgetCheck ⟨D, by omega⟩ hmin
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D - 3 + 41 ≤ d + 41))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 41) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock41HighPhases : ∀ D : Fin 11, 4 ≤ D.val →
    triplingClockFortyOneShallowOffset D.val = 1 ∧
      10 ≤ triplingClockFortyOneShallowExponent D.val - 1 ∧
      triplingClockFortyOneShallowExponent D.val - 1 ≤ 15 := by decide

private theorem clock41OrdinaryMiddle : ∀ D : Fin 18, 11 ≤ D.val → D.val ≠ 13 → D.val ≠ 14 → D.val ≠ 15 →
    triplingClockFortyOneShallowOffset D.val = 1 ∧ 4 < clock41Index D.val := by decide

private theorem clock41Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (hres : v % 9 = 7)
    (hthird : D = 3 → v % 27 = 16) (h81 : 4 ≤ D → v % 81 = 70)
    (hsmall : 5 ≤ D → v % 486 = 475) (hrec : 6 ≤ D → v % 1458 = 961)
    (hwide : 20 ≤ D → v % 4374 = 3877) (h23 : 23 ≤ D → v % 118098 = 117601)
    (h25 : D = 25 → v % 354294 = 353797)
    (hbudget : triplingClockFortyOneShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((triplingClockFortyOneShallowOffset D + 3 ^ triplingClockFortyOneShallowExponent D * v) /
      triplingClockFortyOneShallowDivisor D) := by
  by_cases hlate : D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25
  · have hprice : 2 ^ 23 * v ≤ b := by
      simpa only [triplingClockFortyOneShallowPrice, ite_eq_left hlate] using hbudget
    have hfirst : P v ↔ P ((11 + v) / 243) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW
          (by decide) (by decide) (by decide) (by decide) clock41PlusElevenChecked (hwide (by omega)) hprice hbelow
    have hsecond (h : 23 ≤ D) : P v ↔ P ((29 + v) / 9) := by
      have hh := triplingAgreement_of_dividedAffineCofactorPath hp hW
        (by decide) (by decide) (by decide) (by decide) clock41PlusTwentyNineChecked (h23 h) hprice hbelow
      exact hfirst.trans (by simpa only [one_mul, Nat.add_comm] using hh)
    have hlast (h : D = 25) : P v ↔ P ((227 + v) / 27) := by
      have hh := triplingAgreement_of_dividedAffineCofactorPath hp hW
        (by decide) (by decide) (by decide) (by decide) clock41PlusTwoTwentySevenChecked (h25 h) hprice hbelow
      exact hfirst.trans (by simpa only [one_mul, Nat.add_comm] using hh)
    rcases hlate with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [triplingClockFortyOneShallowOffset, triplingClockFortyOneShallowExponent,
        triplingClockFortyOneShallowDivisor, clock41DenominatorExponent]
    all_goals first | exact hfirst | exact hsecond (by decide) | exact hlast rfl
  have hn1 : ¬ (D = 20 ∨ D = 21) := by tauto
  have hn2 : ¬ (D = 23 ∨ D = 24) := by tauto
  have hn3 : D ≠ 25 := by tauto
  simp only [triplingClockFortyOneShallowDivisor, clock41DenominatorExponent, ite_eq_right hn1,
    ite_eq_right hn2, ite_eq_right hn3, pow_zero, Nat.div_one]
  have hunit : v % 3 = 1 := by rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 9), hres]
  have hunit' : v % 3 ≠ 0 := by rw [hunit]; decide
  by_cases h22 : D = 22
  · subst D
    norm_num [triplingClockFortyOneShallowOffset, triplingClockFortyOneShallowExponent,
      triplingUpperHalvingClock, triplingUpperHalvingExcess]
    simpa only [clock41PlusEightFamily, one_mul, add_zero, Nat.add_comm] using
      triplingAgreement_of_affineCofactorChart hp hW clock41PlusEightChecked
        (hrec (by decide)) (Nat.mod_one _).symm hbudget hbelow
  by_cases h2 : D = 2
  · subst D
    exact (triplingAgreement_of_discountedProtectedPure hp hW (j := 18) (by decide) hv hunit'
      (by rw [hres]; decide) (by rw [hres]; decide) hbudget hbelow).trans
      (clock41PureFromLanding hp (E := 19) (by decide) hv).symm
  by_cases h3 : D = 3
  · subst D
    exact (clock41Third hp hW hv (hthird rfl) hres hbudget hbelow).trans
      (clock41PureFromLanding hp (E := 18) (by decide) hv).symm
  have h4 : 4 ≤ D := by omega
  by_cases hhigh : D ≤ 10
  · obtain ⟨hR, hJ, hM⟩ := clock41HighPhases ⟨D, by omega⟩ h4
    change triplingClockFortyOneShallowOffset D = 1 at hR
    let E := triplingClockFortyOneShallowExponent D
    change 10 ≤ E - 1 at hJ
    change E - 1 ≤ 15 at hM
    have hh : P v ↔ P (3 ^ (E - 1) * v) := by
      by_cases h5 : D ≤ 5
      · have hraw : 2 ^ 33 * v ≤ b := by
          simpa only [triplingClockFortyOneShallowPrice, ite_eq_right hlate, ite_eq_right h22,
            ite_eq_right h2, ite_eq_right h3, ite_eq_left h5] using hbudget
        have h9 := (triplingOddNine_of_unitWithBudget hp hW hv hunit' hraw hbelow).symm
        exact clock41HighFromNine hp hW hJ hM hv hunit (h81 h4) h9
          ((Nat.mul_le_mul_right v (by decide : 2 ^ 31 ≤ 2 ^ 33)).trans hraw) hbelow
      · have hraw : 2 ^ 31 * v ≤ b := by
          simpa only [triplingClockFortyOneShallowPrice, ite_eq_right hlate, ite_eq_right h22,
            ite_eq_right h2, ite_eq_right h3, ite_eq_right h5, ite_eq_left hhigh] using hbudget
        have h9 := clock41Nine hp hW (hrec (by omega))
          ((Nat.mul_le_mul_right v (by decide : clock41NinePrice ≤ 2 ^ 31)).trans hraw) hbelow
        exact clock41HighFromNine hp hW hJ hM hv hunit (h81 h4) h9 hraw hbelow
    rw [hR]
    exact hh.trans (clock41PureFromLanding hp (E := E) (by omega) hv).symm
  have hn5 : ¬ D ≤ 5 := by omega
  have h11 : 11 ≤ D := by omega
  have hnine := hrec (by omega)
  by_cases hspecial : D = 13 ∨ D = 14
  · have hraw : clock41NineWindowPrice 9 * v ≤ b := by
      simpa only [triplingClockFortyOneShallowPrice, ite_eq_right hlate, ite_eq_right h22,
        ite_eq_right h2, ite_eq_right h3, ite_eq_right hn5, ite_eq_right hhigh, ite_eq_left hspecial] using hbudget
    have hm := clock41MiddleMixedSix hp hW hv hunit (h81 h4) hnine hraw hbelow
    have h24 : 2 ^ 24 * v ≤ b :=
      (Nat.mul_le_mul_right v (by decide : 2 ^ 24 ≤ clock41NineWindowPrice 9)).trans hraw
    rcases hspecial with rfl | rfl
    · exact hm.trans ((clock41SixAtSix hp hW hv (h81 h4) h24 hbelow).symm.trans
        (clock41PureFromLanding hp (E := 7) (by decide) hv).symm)
    · exact hm
  by_cases h15 : D = 15
  · subst D
    have h : P v ↔ P (3 * v) := by
      simpa only [clock41ThreeFamily, one_mul, add_zero] using
        triplingAgreement_of_affineCofactorChart hp hW clock41ThreeChecked
          (hsmall (by decide)) (Nat.mod_one _).symm hbudget hbelow
    exact h.trans (clock41PureFromLanding hp (E := 2) (by decide) hv).symm
  by_cases h18 : D = 18
  · subst D
    have h : P v ↔ P (81 * v) := by
      simpa only [clock41FourthFamily, one_mul, add_zero] using
        triplingAgreement_of_affineCofactorChart hp hW clock41FourthChecked
          hnine (Nat.mod_one _).symm hbudget hbelow
    exact h.trans (clock41PureFromLanding hp (E := 5) (by decide) hv).symm
  by_cases h19 : D = 19
  · subst D
    have hstart : P v ↔ P (3 ^ 3 * v) := clock41NineWindow hp hW hv hnine (z := 6) (by decide) hbudget hbelow
    have hr : v % 243 = 232 := by rw [← Nat.mod_mod_of_dvd v (by decide : 243 ∣ 486), hsmall (by decide)]
    have hm : (6 + 2 ^ 10 * v) % 243 = 163 := by omega
    have h24 : 2 ^ 24 * v ≤ b :=
      (Nat.mul_le_mul_right v (by decide : 2 ^ 24 ≤ clock41NineWindowPrice 6)).trans hbudget
    have h := hstart.trans (clock41Six hp hW (i := 3) (by decide) (by decide) hv (by decide) (by decide) hm
      (by decide) (by decide) (by decide) h24 hbelow)
    norm_num [triplingClockFortyOneShallowOffset, triplingClockFortyOneShallowExponent,
      triplingUpperHalvingClock, triplingUpperHalvingExcess, triplingMixedPhaseLabel] at h ⊢
    exact h
  have h17 : D ≤ 17 := by omega
  have h13 : D ≠ 13 := by tauto
  have h14 : D ≠ 14 := by tauto
  obtain ⟨hR, hz⟩ := clock41OrdinaryMiddle ⟨D, by omega⟩ h11 h13 h14 h15
  change triplingClockFortyOneShallowOffset D = 1 at hR
  change 4 < clock41Index D at hz
  have hraw : clock41NineWindowPrice (clock41Index D) * v ≤ b := by
    simpa only [triplingClockFortyOneShallowPrice, ite_eq_right hlate, ite_eq_right h22,
      ite_eq_right h2, ite_eq_right h3, ite_eq_right hn5, ite_eq_right hhigh, ite_eq_right hspecial,
      ite_eq_right h15, ite_eq_right h18, ite_eq_right h19] using hbudget
  have h := clock41NineWindow hp hW hv hnine hz hraw hbelow
  let E := triplingClockFortyOneShallowExponent D
  have hidx : clock41Index D = 2 * (E - 1) := by
    simp only [clock41Index, triplingPositiveLandingPhaseIndex, hR, ite_true, E]
  have hE : 1 ≤ E := by rw [hidx] at hz; omega
  rw [hidx, show (2 * (E - 1)) / 2 = E - 1 by omega, show (2 * (E - 1)) % 2 = 0 by omega] at h
  rw [hR]
  exact h.trans (clock41PureFromLanding hp hE hv).symm

theorem triplingAgreement_of_clockFortyOneShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 2 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 41 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 41 * v by positivity)) hshape
  have hres18 : v % 18 = 7 :=
    triplingUpperCofactorResidue (m := 2) (r := 7) hDlo (by decide) hshape hv (by decide)
  have hres : v % 9 = 7 := by rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 18), hres18]
  have hthird (h : D = 3) : v % 27 = 16 := by
    have hh : v % 54 = 43 :=
      triplingUpperCofactorResidue (m := 3) (r := 43) (by omega) (by decide) hshape hv (by decide)
    rw [← Nat.mod_mod_of_dvd v (by decide : 27 ∣ 54), hh]
  have h81 (h : 4 ≤ D) : v % 81 = 70 := by
    have hh : v % 162 = 151 :=
      triplingUpperCofactorResidue (m := 4) (r := 151) h (by decide) hshape hv (by decide)
    rw [← Nat.mod_mod_of_dvd v (by decide : 81 ∣ 162), hh]
  have hsmall (h : 5 ≤ D) : v % 486 = 475 :=
    triplingUpperCofactorResidue (m := 5) (r := 475) h (by decide) hshape hv (by decide)
  have hrec (h : 6 ≤ D) : v % 1458 = 961 :=
    triplingUpperCofactorResidue (m := 6) (r := 961) h (by decide) hshape hv (by decide)
  have hwide (h : 20 ≤ D) : v % 4374 = 3877 :=
    triplingUpperCofactorResidue (m := 7) (r := 3877) (by omega) (by decide) hshape hv (by decide)
  have h23 (h : 23 ≤ D) : v % 118098 = 117601 :=
    triplingUpperCofactorResidue (m := 10) (r := 117601) (by omega) (by decide) hshape hv (by decide)
  have h25 (h : D = 25) : v % 354294 = 353797 :=
    triplingUpperCofactorResidue (m := 11) (r := 353797) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock41Label hp (shortcutFork_halvings d u)).trans
    (clock41Label hp (triplingClockFortyOneShallowLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 41) hphase hshape
  have hcmp := clock41Comparison hp hW hDlo hDhi hv hres hthird h81 hsmall hrec hwide h23 h25
    (clock41ShallowPrice hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingPositive_phaseWindowFromFour
#print axioms triplingClockFortyOneShallowLanding
#print axioms triplingAgreement_of_clockFortyOneShallow

end CollatzConjecture
