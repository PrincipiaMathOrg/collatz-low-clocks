import Collatz.Ledger.TriplingClockFortyFourShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

private theorem clock43Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock43WeightLower {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) (b : ℕ) :
    b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)

private theorem clock43AffinePrice {a s B b v : ℕ} (hv : Odd v) (hcoef : a + s < B)
    (hprice : B * v ≤ b) : a + s * v < b := by
  have h : a + s * v ≤ (a + s) * v := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  exact h.trans_lt ((Nat.mul_lt_mul_of_pos_right hcoef hv.pos).trans_le hprice)

private theorem clock43PureFromLanding {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {E v : ℕ} (hE : 1 ≤ E) (hv : Odd v) : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
  simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using
    triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)

private theorem clock43LandingLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {R E v : ℕ} (hR : R = 1 ∨ R = 2) (hz : 4 ≤ triplingPositiveLandingPhaseIndex R E) (hv : Odd v) :
    P (R + 3 ^ E * v) ↔ P (triplingMixedPhaseLabel v
      (triplingPositiveLandingPhaseIndex R E / 2) (triplingPositiveLandingPhaseIndex R E % 2)) := by
  rcases hR with rfl | rfl
  · change 4 ≤ 2 * (E - 1) at hz
    change P (1 + 3 ^ E * v) ↔ P (triplingMixedPhaseLabel v ((2 * (E - 1)) / 2) ((2 * (E - 1)) % 2))
    rw [show (2 * (E - 1)) / 2 = E - 1 by omega, show (2 * (E - 1)) % 2 = 0 by omega]
    exact clock43PureFromLanding hp (by omega) hv
  · change 4 ≤ 2 * (E - 2) + 1 at hz
    change P (2 + 3 ^ E * v) ↔
      P (triplingMixedPhaseLabel v ((2 * (E - 2) + 1) / 2) ((2 * (E - 2) + 1) % 2))
    rw [show (2 * (E - 2) + 1) / 2 = E - 2 by omega, show (2 * (E - 2) + 1) % 2 = 1 by omega]
    simp only [triplingMixedPhaseLabel, ite_false, one_ne_zero, show E - 2 + 2 = E by omega]

def triplingPositivePhasedFourBase (i e v : ℕ) : ℕ := 4 + 2 ^ (2 * i + 2 + e) * (3 * v)

/-- The 4 and 35 references join adjacent pure phases at even precision
and adjacent mixed phases at odd precision. -/
theorem triplingPositive_nextPhase_fromFour {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b v i e : ℕ} (hi : 4 ≤ i) (he : e ≤ 1) (hv : Odd v)
    (hunit : (2 ^ e * v) % 3 = 2) (hprice : W (triplingPositivePhasedFourBase i e v) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel v i e) ↔ P (triplingMixedPhaseLabel v (i + 1) e) := by
  have hc : triplingPositivePhasedFourBase i e v = triplingPositiveFourBase i (2 ^ e * v) := by
    unfold triplingPositivePhasedFourBase triplingPositiveFourBase
    rw [pow_add]
    ring
  have hmod : triplingPositivePhasedFourBase i e v % 9 = 1 := by
    rw [hc]
    exact triplingPositive_fourBaseAdmissible hunit
  exact triplingPositive_mixedAnchorBridge hp (A := 4) (H := 2 * i + 2 + e) (m := 1)
    (l := 2) (r := 10) (ol := 0) (or := 3) (kl := i) (kr := i - 4)
    (il := i) (ir := i + 1) (el := e) (er := e) (by decide) hv he he
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by simpa only [pow_one, triplingPositivePhasedFourBase] using hmod)
    (by simpa only [pow_one, triplingPositivePhasedFourBase] using hprice) hbelow

/-- The references 6 and 53 join the pure and mixed labels at the same index. -/
theorem triplingPositive_mixedFromSix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b v i : ℕ} (hi : 3 ≤ i) (hv : Odd v)
    (hmod : (6 + 2 ^ (2 * i + 4) * v) % 9 = 1)
    (hprice : W (6 + 2 ^ (2 * i + 4) * v) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ i * v) ↔ P (triplingMixedPhaseLabel v i 1) := by
  have h := triplingPositive_mixedAnchorBridge hp (A := 6) (H := 2 * i + 4) (m := 0)
    (l := 6) (r := 9) (ol := 2) (or := 2) (kl := i - 1) (kr := i - 3)
    (il := i) (ir := i) (el := 0) (er := 1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by simpa only [pow_zero, one_mul] using hmod) (by simpa only [pow_zero, one_mul] using hprice) hbelow
  simpa only [triplingMixedPhaseLabel, ite_true] using h

def triplingPositiveDiscountedPurePrice (j : ℕ) : ℕ := triplingPositiveDiscountedEntryPrice (j - 1)

/-- A high pure target can pay for the protected window only through the
preceding mixed phase, then use the cheaper last comparison. -/
theorem triplingAgreement_of_discountedProtectedPure {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v j : ℕ} (hj : 14 ≤ j) (hv : Odd v) (hunit : v % 3 ≠ 0)
    (h1 : v % 9 ≠ 1) (h3 : v % 9 ≠ 3) (hprice : triplingPositiveDiscountedPurePrice j * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ j * v) := by
  let i := j - 1
  have hi : 13 ≤ i := by omega
  have hentry := triplingAgreement_of_discountedProtectedEntry hp hW hi (by decide : (1 : ℕ) ≤ 1)
    hv hunit h1 h3 hprice hbelow
  have hpow : (3 : ℕ) ^ (i - 9) ≤ 3 ^ (max 14 i - 9) :=
    Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (Nat.sub_le_sub_right (le_max_right _ _) 9)
  have hc : 19 + 2 ^ 14 * 3 ^ (i - 4) ≤ triplingPositiveMixedProxy (max 14 i) 1 := by
    unfold triplingPositiveMixedProxy
    rw [mul_one, show i - 4 = 5 + (i - 9) by omega, pow_add, ← mul_assoc]
    exact Nat.add_le_add (by decide) ((Nat.mul_le_mul_right _ (by decide : 2 ^ 14 * 3 ^ 5 ≤ 2 ^ 24)).trans
      (Nat.mul_le_mul_left _ hpow))
  have hcoef : 19 + 2 ^ 14 * 3 ^ (i - 4) < triplingPositiveDiscountedPurePrice j :=
    hc.trans_lt ((Nat.lt_succ_self _).trans_le (le_max_right _ _))
  have hcost : 19 + 2 ^ 14 * (3 ^ (i - 4) * v) < b := by
    rw [← mul_assoc]
    exact clock43AffinePrice hv hcoef hprice
  have hlast := triplingPositive_nextFromMixedOfPrice hp hW (by omega : 8 ≤ i) hv hcost hbelow
  rw [show i + 1 = j by omega] at hlast
  exact hentry.trans hlast

private theorem clock43AnchorPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b c r s : ℕ} (h16 : c % 16 = r) (hr : r = 2 ∨ r = 4 ∨ r = 6)
    (h243 : c % 243 = s) (h1 : s ≠ 1) (h17 : s ≠ 226) (hs9 : s % 9 = 1) (hprice : c < b) :
    c % 9 = 1 ∧ W c < W b := by
  have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]; omega
  have hlight := triplingEvenHelper_weight_of_residues hW he (by omega) (by omega)
    (by rw [h243]; exact h1) (by rw [h243]; exact h17)
  exact ⟨by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 243), h243, hs9],
    hlight.le.trans_lt (hprice.trans_le (clock43WeightLower hW b))⟩

private theorem clock43NextTwo {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v i : ℕ} (hi : i = 8 ∨ i = 11) (hv : Odd v) (hr : v % 243 = 58)
    (hraw : 2 ^ 28 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ i * v) ↔ P (3 ^ (i + 1) * v) := by
  let c := 2 + 2 ^ (2 * i + 3) * v
  have h16 : c % 16 = 2 := by rcases hi with rfl | rfl <;> dsimp [c] <;> omega
  have hc : c % 243 = (if i = 8 then 172 else 190) := by rcases hi with rfl | rfl <;> dsimp [c] <;> omega
  have hcoef : 2 + 2 ^ (2 * i + 3) < 2 ^ 28 := by rcases hi with rfl | rfl <;> decide
  obtain ⟨hmod, hprice⟩ := clock43AnchorPrice hW h16 (Or.inl rfl) hc
    (by rcases hi with rfl | rfl <;> decide) (by rcases hi with rfl | rfl <;> decide)
    (by rcases hi with rfl | rfl <;> decide) (clock43AffinePrice hv hcoef hraw)
  exact triplingPositive_nextPure_fromTwo hp (by omega) hv hmod hprice hbelow

private theorem clock43Head {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 243 = 58) (hraw : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ 9 * v) ↔ P (3 ^ 11 * v) := by
  let c := 212 + 2 ^ 27 * v
  have h16 : c % 16 = 4 := by dsimp [c]; omega
  have hc : c % 243 = 235 := by dsimp [c]; omega
  obtain ⟨hmod, hprice⟩ := clock43AnchorPrice hW h16 (Or.inr (Or.inl rfl)) hc
    (by decide) (by decide) (by decide)
    (clock43AffinePrice hv (by decide : 212 + 2 ^ 27 < 2 ^ 28) hraw)
  have hmix := triplingPositive_mixedNext_from212 hp (i := 9) (by decide) hv hmod hprice hbelow
  have hcost : 19 + 2 ^ 14 * (3 ^ (10 - 4) * v) < b := by
    rw [← mul_assoc]
    exact clock43AffinePrice hv (by decide) hraw
  exact hmix.trans (triplingPositive_nextFromMixedOfPrice hp hW (i := 10) (by decide) hv hcost hbelow)

private theorem clock43ShortHigh {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v j : ℕ} (hj : j = 12 ∨ j = 13) (hv : Odd v) (hunit : v % 3 ≠ 0) (hr : v % 243 = 58)
    (hprice : triplingPositiveBeforePurePrice 9 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (3 ^ j * v) := by
  have h28 : 2 ^ 28 * v ≤ b :=
    (Nat.mul_le_mul_right v (by decide : 2 ^ 28 ≤ triplingPositiveBeforePurePrice 9)).trans hprice
  have h29 : 2 ^ 29 * v ≤ b :=
    (Nat.mul_le_mul_right v (by decide : 2 ^ 29 ≤ triplingPositiveBeforePurePrice 9)).trans hprice
  have h9 := triplingAgreement_of_mixedEntryBeforePure hp hW (p := 9) (by decide) hv hunit hprice hbelow
  have h12 := h9.trans ((clock43Head hp hW hv hr h28 hbelow).trans
    (clock43NextTwo hp hW (i := 11) (Or.inr rfl) hv hr h28 hbelow))
  rcases hj with rfl | rfl
  · exact h12
  · let c := triplingPositiveMixedProxy 12 v
    have hc : c = 172 + 452984832 * v := by
      dsimp only [c, triplingPositiveMixedProxy]
      rw [← mul_assoc, show (2 : ℕ) ^ 24 * 3 ^ (12 - 9) = 452984832 by decide]
    have hm : c % 243 = 37 := by rw [hc]; omega
    have hmod : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 243), hm]
    have hcost : c < b := by rw [hc]; exact clock43AffinePrice hv (by decide) h29
    have hmix := triplingPositive_mixedEndpoint_ofProxyResidue hp hW (i := 12) (by decide) hv hmod
      (by change c % 243 ≠ 1; rw [hm]; decide) (by change c % 243 ≠ 226; rw [hm]; decide) hcost hbelow
    have hlast : 19 + 2 ^ 14 * (3 ^ (12 - 4) * v) < b := by
      rw [← mul_assoc]
      exact clock43AffinePrice hv (by decide) h29
    exact h12.trans (hmix.trans (triplingPositive_nextFromMixedOfPrice hp hW (i := 12) (by decide) hv hlast hbelow))

private def clock43NineFamily : TriplingAffineCofactorFamily := ⟨1458, 787, 29 * 2 ^ 24, 1, 0, 9, 0⟩

private theorem clock43NineChecked :
    (⟨0, 0, [⟨201474, 9, 0, 3, true, 0, 8, true⟩, ⟨12895362, 15, 0, 4, false, 2, 8, true⟩,
      ⟨1611909, 12, 0, 2, false, 7, 4, true⟩, ⟨3223809, 13, 0, 2, false, 2, 3, true⟩,
      ⟨100740, 8, 0, 1, false, 8, 3, true⟩, ⟨21250, 1, 3, 0, true, 7, 0, true⟩], (1, 1)⟩ :
      TriplingAffineCofactorChart).checked clock43NineFamily = true := by decide

private def clock43NineWindowPrice (z : ℕ) : ℕ :=
  max (29 * 2 ^ 24) (1048576 * triplingPositiveSmallPhaseBase 1 (z - 1) + 1)

private theorem clock43NineWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v z : ℕ} (hv : Odd v) (hr : v % 1458 = 787) (hz : 4 ≤ z)
    (hprice : clock43NineWindowPrice z * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingMixedPhaseLabel v (z / 2) (z % 2)) := by
  have hentry : (29 * 2 ^ 24) * v ≤ b := (Nat.mul_le_mul_right v (le_max_left _ _)).trans hprice
  have hnine : P v ↔ P (9 * v) := by
    simpa only [clock43NineFamily, one_mul, add_zero] using
      triplingAgreement_of_affineCofactorChart hp hW clock43NineChecked hr (Nat.mod_one _).symm hentry hbelow
  by_cases he : z = 4
  · rwa [he]
  have hbase : triplingPositiveSmallPhaseBase v (z - 1) ≤ triplingPositiveSmallPhaseBase 1 (z - 1) * v := by
    unfold triplingPositiveSmallPhaseBase
    rw [mul_one, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add hv.pos le_rfl
  have hcost : 1048576 * triplingPositiveSmallPhaseBase v (z - 1) < W b := calc
    _ ≤ 1048576 * (triplingPositiveSmallPhaseBase 1 (z - 1) * v) := Nat.mul_le_mul_left _ hbase
    _ < b := by
      rw [← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right ((Nat.lt_succ_self _).trans_le (le_max_right _ _)) hv.pos).trans_le hprice
    _ ≤ W b := clock43WeightLower hW b
  exact hnine.trans (triplingPositive_smallPhaseCapWindow hp hW.2.1 hv (a := 4) (by decide)
    (by omega) hcost hbelow)

private theorem clock43MixedSeven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hunit : v % 3 = 1) (hr : v % 243 = 58) (hnine : v % 1458 = 787)
    (hprice : clock43NineWindowPrice 13 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingMixedPhaseLabel v 7 1) := by
  have hmix := clock43NineWindow hp hW hv hnine (z := 13) (by decide) hprice hbelow
  let c := triplingPositivePhasedFourBase 6 1 v
  have hc : c = 4 + 98304 * v := by
    dsimp only [c, triplingPositivePhasedFourBase]
    rw [← mul_assoc, show (2 : ℕ) ^ 15 * 3 = 98304 by decide]
  have h16 : c % 16 = 4 := by rw [hc]; omega
  have hm : c % 243 = 127 := by rw [hc]; omega
  have hcost : c < b := by
    rw [hc]
    exact clock43AffinePrice hv (by decide) hprice
  obtain ⟨_, hlight⟩ := clock43AnchorPrice hW h16 (Or.inr (Or.inl rfl)) hm
    (by decide) (by decide) (by decide) hcost
  have hval : (2 ^ 1 * v) % 3 = 2 := by rw [Nat.mul_mod, hunit]; decide
  exact hmix.trans (triplingPositive_nextPhase_fromFour hp (i := 6) (e := 1) (by decide) (by decide)
    hv hval hlight hbelow)

private theorem clock43PureSeven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 243 = 58) (hprice : clock43NineWindowPrice 13 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (triplingMixedPhaseLabel v 7 1) ↔ P (3 ^ 7 * v) := by
  let c := 6 + 2 ^ 18 * v
  have h16 : c % 16 = 6 := by dsimp [c]; omega
  have hm : c % 243 = 91 := by dsimp [c]; omega
  obtain ⟨hc9, hc⟩ := clock43AnchorPrice hW h16 (Or.inr (Or.inr rfl)) hm
    (by decide) (by decide) (by decide) (clock43AffinePrice hv (by decide : 6 + 2 ^ 18 < clock43NineWindowPrice 13) hprice)
  exact (triplingPositive_mixedFromSix hp (i := 7) (by decide) hv hc9 hc hbelow).symm

private def clock43MixedZeroFamily : TriplingAffineCofactorFamily := ⟨486, 301, 2 ^ 27, 1, 0, 9, 2⟩

private theorem clock43MixedZeroChecked :
    (⟨0, 0, [⟨115677, 8, 0, 2, false, 1, 8, true⟩, ⟨7403538, 14, 0, 1, true, 8, 14, false⟩,
      ⟨97606, 3, 3, 0, true, 14, 3, false⟩, ⟨231364, 9, 0, 0, true, 3, 9, false⟩], (9, 1)⟩ :
      TriplingAffineCofactorChart).checked clock43MixedZeroFamily = true := by decide

def triplingDividedCofactorArm (r s a A q : ℕ) : EarlySignedAffine := ⟨(a * r + A) / q, (a * s) / q⟩

private theorem triplingDividedCofactorArm_value {r s a A q j v : ℕ} (hv : v = r + s * j)
    (hq : 0 < q) (hd : q ∣ a * s) :
    (triplingDividedCofactorArm r s a A q).value j = (a * v + A) / q := by
  obtain ⟨k, hk⟩ := hd
  change (a * r + A) / q + (a * s / q) * j = (a * v + A) / q
  rw [hk, Nat.mul_div_cancel_left _ hq, hv,
    show a * (r + s * j) + A = (a * r + A) + (k * j) * q by rw [mul_add, ← mul_assoc, hk]; ring]
  exact (Nat.add_mul_div_right _ _ hq).symm

/-- Replay a single paid chart on a whole cofactor progression even when
one or both endpoints have a denominator. -/
theorem triplingAgreement_of_dividedAffineCofactorPath {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v price r s a A q c C Q : ℕ} {path : List EarlySignedStep} {finish : ℕ × ℕ}
    (hq : 0 < q) (hQ : 0 < Q) (hql : q ∣ a * s) (hQr : Q ∣ c * s)
    (hchecked : earlySignedCheck ⟨price * r, price * s⟩ (triplingDividedCofactorArm r s c C Q)
      0 finish (triplingDividedCofactorArm r s a A q) path = true)
    (hr : v % s = r) (hprice : price * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P ((a * v + A) / q) ↔ P ((c * v + C) / Q) := by
  let j := v / s
  have hv : v = r + s * j := by rw [← hr]; exact (Nat.mod_add_div _ _).symm
  have hraw : (⟨price * r, price * s⟩ : EarlySignedAffine).value j ≤ b := by
    change price * r + (price * s) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hprice
  have hcmp := earlySignedCheck_sound hp hW hchecked j hraw hbelow
  rwa [triplingDividedCofactorArm_value hv hq hql, triplingDividedCofactorArm_value hv hQ hQr] at hcmp

private theorem clock43PlusTwentyThreeChecked :
    earlySignedCheck ⟨2 ^ 25 * 3703, 2 ^ 25 * 4374⟩ (triplingDividedCofactorArm 3703 4374 1 23 81)
      0 (5, 1) (triplingDividedCofactorArm 3703 4374 1 0 1)
      [⟨79002, 7, 0, 3, true, 1, 7, true⟩, ⟨19764, 5, 0, 4, true, 7, 5, true⟩] = true := by decide

private theorem clock43PlusEightChecked :
    earlySignedCheck ⟨2 ^ 25 * 3703, 2 ^ 25 * 4374⟩ (triplingDividedCofactorArm 3703 4374 1 8 3)
      0 (3, 1) (triplingDividedCofactorArm 3703 4374 1 0 1)
      [⟨79002, 7, 0, 3, true, 1, 7, true⟩, ⟨19764, 5, 0, 4, true, 7, 5, true⟩,
       ⟨1242, 1, 0, 3, false, 5, 1, true⟩, ⟨4950, 3, 0, 2, false, 1, 3, true⟩] = true := by decide

private theorem clock43PlusFiftyNineChecked :
    earlySignedCheck ⟨2 ^ 25 * 73687, 2 ^ 25 * 118098⟩ (triplingDividedCofactorArm 73687 118098 1 59 9)
      0 (13, 1) (triplingDividedCofactorArm 73687 118098 1 23 81)
      [⟨465921, 10, 0, 2, true, 1, 10, true⟩, ⟨58242, 7, 0, 1, true, 10, 7, true⟩,
       ⟨465996, 10, 0, 1, true, 7, 10, true⟩, ⟨3728187, 13, 0, 4, true, 10, 13, true⟩] = true := by decide

def triplingClockFortyThreeShallowOffset (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 23 else
    if D = 23 ∨ D = 24 then 8 else
      if D = 25 then 59 else if D = 22 then 2 else 1 + (43 - triplingUpperHalvingClock D) % 2

def triplingClockFortyThreeShallowExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25 then 0 else
    triplingUpperHalvingExcess D + (43 - triplingUpperHalvingClock D + 1) / 2

private def clock43DenominatorExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 4 else if D = 23 ∨ D = 24 then 1 else if D = 25 then 2 else 0

def triplingClockFortyThreeShallowDivisor (D : ℕ) : ℕ := 3 ^ clock43DenominatorExponent D

private def clock43Index (D : ℕ) : ℕ :=
  triplingPositiveLandingPhaseIndex (triplingClockFortyThreeShallowOffset D)
    (triplingClockFortyThreeShallowExponent D)

private def clock43PureEightPrice : ℕ :=
  max (2 ^ 33) (1048576 * triplingPositiveSmallPhaseBase 1 15 + 1)

def triplingClockFortyThreeShallowPrice (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25 then 2 ^ 25 else
    if D = 22 then 2 ^ 27 else
      if D ≤ 6 then triplingPositiveDiscountedPurePrice (clock43Index D / 2) else
        if D ≤ 9 then triplingPositiveBeforePurePrice 9 else
          if D = 10 then clock43PureEightPrice else
            if D = 13 ∨ D = 14 then clock43NineWindowPrice 13 else clock43NineWindowPrice (clock43Index D)

private theorem clock43Reference : ∀ D : Fin 26, 2 ≤ D.val →
    clock43DenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 43 (clock43DenominatorExponent D.val)
        (triplingClockFortyThreeShallowExponent D.val) (triplingClockFortyThreeShallowOffset D.val) 1 := by decide

theorem triplingClockFortyThreeShallowLanding {D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 43 * v) :
    shortcutStep^[43] u = (triplingClockFortyThreeShallowOffset D +
      3 ^ triplingClockFortyThreeShallowExponent D * v) / triplingClockFortyThreeShallowDivisor D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (43 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock43Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [triplingClockFortyThreeShallowDivisor, ← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock43BudgetCheck : ∀ D : Fin 26, 2 ≤ D.val →
    3 ^ D.val * triplingClockFortyThreeShallowPrice D.val ≤ 2 ^ (D.val - 3 + 43) := by decide

private theorem clock43ShallowPrice {d D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 43 * v) :
    triplingClockFortyThreeShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock43BudgetCheck ⟨D, by omega⟩ hmin
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D - 3 + 43 ≤ d + 43))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 43) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock43HighPhases : ∀ D : Fin 10, 2 ≤ D.val →
    triplingClockFortyThreeShallowOffset D.val = 1 ∧
      ((D.val ≤ 6 → 14 ≤ triplingClockFortyThreeShallowExponent D.val - 1) ∧
        (7 ≤ D.val → triplingClockFortyThreeShallowExponent D.val - 1 = 12 ∨
          triplingClockFortyThreeShallowExponent D.val - 1 = 13)) := by decide

private theorem clock43MiddlePhases : ∀ D : Fin 20, 11 ≤ D.val →
    (triplingClockFortyThreeShallowOffset D.val = 1 ∨ triplingClockFortyThreeShallowOffset D.val = 2) ∧
      4 ≤ clock43Index D.val := by decide

private theorem clock43Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (hres : v % 9 = 4)
    (hrec : 7 ≤ D → v % 1458 = 787) (hwide : 20 ≤ D → v % 4374 = 3703)
    (h25res : D = 25 → v % 118098 = 73687)
    (hbudget : triplingClockFortyThreeShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((triplingClockFortyThreeShallowOffset D + 3 ^ triplingClockFortyThreeShallowExponent D * v) /
      triplingClockFortyThreeShallowDivisor D) := by
  by_cases hlate : D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25
  · have hprice : 2 ^ 25 * v ≤ b := by
      simpa only [triplingClockFortyThreeShallowPrice, ite_eq_left hlate] using hbudget
    have hres' := hwide (by omega)
    have hfirst : P v ↔ P ((23 + v) / 81) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW
          (by decide) (by decide) (by decide) (by decide) clock43PlusTwentyThreeChecked hres' hprice hbelow
    have hsecond : P v ↔ P ((8 + v) / 3) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW
          (by decide) (by decide) (by decide) (by decide) clock43PlusEightChecked hres' hprice hbelow
    have hlast (hD : D = 25) : P v ↔ P ((59 + v) / 9) := by
      have h := triplingAgreement_of_dividedAffineCofactorPath hp hW
        (by decide) (by decide) (by decide) (by decide) clock43PlusFiftyNineChecked (h25res hD) hprice hbelow
      exact hfirst.trans (by simpa only [one_mul, Nat.add_comm] using h)
    rcases hlate with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [triplingClockFortyThreeShallowOffset, triplingClockFortyThreeShallowExponent,
        triplingClockFortyThreeShallowDivisor, clock43DenominatorExponent]
    all_goals first | exact hfirst | exact hsecond | exact hlast rfl
  have hn1 : ¬ (D = 20 ∨ D = 21) := by tauto
  have hn2 : ¬ (D = 23 ∨ D = 24) := by tauto
  have hn3 : D ≠ 25 := by tauto
  simp only [triplingClockFortyThreeShallowDivisor, clock43DenominatorExponent, ite_eq_right hn1,
    ite_eq_right hn2, ite_eq_right hn3, pow_zero, Nat.div_one]
  have hunit : v % 3 = 1 := by rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 9), hres]
  have hunit' : v % 3 ≠ 0 := by rw [hunit]; decide
  have hr (h : 7 ≤ D) : v % 243 = 58 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 243 ∣ 1458), hrec h]
  by_cases h22 : D = 22
  · subst D
    norm_num [triplingClockFortyThreeShallowOffset, triplingClockFortyThreeShallowExponent,
      triplingUpperHalvingClock, triplingUpperHalvingExcess]
    have hrec' : v % 486 = 301 := by rw [← Nat.mod_mod_of_dvd v (by decide : 486 ∣ 1458), hrec (by decide)]
    simpa only [clock43MixedZeroFamily, one_mul, add_zero, Nat.add_comm] using
      triplingAgreement_of_affineCofactorChart hp hW clock43MixedZeroChecked
        hrec' (Nat.mod_one _).symm hbudget hbelow
  by_cases hhigh : D ≤ 9
  · obtain ⟨hR, hE⟩ := clock43HighPhases ⟨D, by omega⟩ hlo
    change triplingClockFortyThreeShallowOffset D = 1 at hR
    let E := triplingClockFortyThreeShallowExponent D
    change (D ≤ 6 → 14 ≤ E - 1) ∧ (7 ≤ D → E - 1 = 12 ∨ E - 1 = 13) at hE
    have hi : clock43Index D / 2 = E - 1 := by
      simp only [clock43Index, triplingPositiveLandingPhaseIndex, hR, ite_true, E]
      omega
    have hpos : 1 ≤ E := by
      by_cases hh : D ≤ 6
      · have hn : 14 ≤ E - 1 := hE.1 hh
        omega
      · have hn : E - 1 = 12 ∨ E - 1 = 13 := hE.2 (by omega)
        omega
    have hland := clock43PureFromLanding hp hpos hv
    rw [hR]
    by_cases h6 : D ≤ 6
    · have hj : 14 ≤ E - 1 := hE.1 h6
      have hprice : triplingPositiveDiscountedPurePrice (E - 1) * v ≤ b := by
        rw [← hi]
        simpa only [triplingClockFortyThreeShallowPrice, ite_eq_right hlate, ite_eq_right h22,
          ite_eq_left h6] using hbudget
      exact (triplingAgreement_of_discountedProtectedPure hp hW hj hv hunit'
        (by rw [hres]; decide) (by rw [hres]; decide) hprice hbelow).trans hland.symm
    · have hj : E - 1 = 12 ∨ E - 1 = 13 := hE.2 (by omega)
      have hprice : triplingPositiveBeforePurePrice 9 * v ≤ b := by
        simpa only [triplingClockFortyThreeShallowPrice, ite_eq_right hlate, ite_eq_right h22,
          ite_eq_right h6, ite_eq_left hhigh] using hbudget
      exact (clock43ShortHigh hp hW hj hv hunit' (hr (by omega)) hprice hbelow).trans hland.symm
  by_cases h10 : D = 10
  · subst D
    have hentry := triplingAgreement_of_pricedPositiveLanding hp hW (R := 1) (E := 9)
      (price := clock43PureEightPrice) hv hunit' (Or.inl rfl) (by decide) (by decide) (by decide) hbudget hbelow
    have h8 : P v ↔ P (3 ^ 8 * v) :=
      hentry.trans (clock43PureFromLanding hp (E := 9) (by decide) hv)
    have h28 : 2 ^ 28 * v ≤ b :=
      (Nat.mul_le_mul_right v (by decide : 2 ^ 28 ≤ clock43PureEightPrice)).trans hbudget
    have h9 := h8.trans (clock43NextTwo hp hW (i := 8) (Or.inl rfl) hv (hr (by decide)) h28 hbelow)
    exact h9.trans ((clock43Head hp hW hv (hr (by decide)) h28 hbelow).trans
      (clock43PureFromLanding hp (E := 12) (by decide) hv).symm)
  have h6 : ¬ D ≤ 6 := by omega
  by_cases hspecial : D = 13 ∨ D = 14
  · have hprice : clock43NineWindowPrice 13 * v ≤ b := by
      simpa only [triplingClockFortyThreeShallowPrice, ite_eq_right hlate, ite_eq_right h22,
        ite_eq_right h6, ite_eq_right hhigh, ite_eq_right h10, ite_eq_left hspecial] using hbudget
    have hmix := clock43MixedSeven hp hW hv hunit (hr (by omega)) (hrec (by omega)) hprice hbelow
    rcases hspecial with rfl | rfl
    · exact hmix.trans ((clock43PureSeven hp hW hv (hr (by decide)) hprice hbelow).trans
        (clock43PureFromLanding hp (E := 8) (by decide) hv).symm)
    · exact hmix
  have h11 : 11 ≤ D := by omega
  have h19 : D ≤ 19 := by omega
  obtain ⟨hR, hz⟩ := clock43MiddlePhases ⟨D, by omega⟩ h11
  have hprice : clock43NineWindowPrice (clock43Index D) * v ≤ b := by
    simpa only [triplingClockFortyThreeShallowPrice, ite_eq_right hlate, ite_eq_right h22,
      ite_eq_right h6, ite_eq_right hhigh, ite_eq_right h10, ite_eq_right hspecial] using hbudget
  exact (clock43NineWindow hp hW hv (hrec (by omega)) hz hprice hbelow).trans
    (clock43LandingLabel hp hR hz hv).symm

theorem triplingAgreement_of_clockFortyThreeShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 2 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 43 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 43 * v by positivity)) hshape
  have hres18 : v % 18 = 13 :=
    triplingUpperCofactorResidue (m := 2) (r := 13) hDlo (by decide) hshape hv (by decide)
  have hres : v % 9 = 4 := by rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 18), hres18]
  have hrec (h : 7 ≤ D) : v % 1458 = 787 :=
    triplingUpperCofactorResidue (m := 6) (r := 787) (by omega) (by decide) hshape hv (by decide)
  have hwide (h : 20 ≤ D) : v % 4374 = 3703 :=
    triplingUpperCofactorResidue (m := 7) (r := 3703) (by omega) (by decide) hshape hv (by decide)
  have h25res (h : D = 25) : v % 118098 = 73687 :=
    triplingUpperCofactorResidue (m := 10) (r := 73687) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock43Label hp (shortcutFork_halvings d u)).trans
    (clock43Label hp (triplingClockFortyThreeShallowLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 43) hphase hshape
  have hcmp := clock43Comparison hp hW hDlo hDhi hv hres hrec hwide h25res
    (clock43ShallowPrice hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingPositive_nextPhase_fromFour
#print axioms triplingPositive_mixedFromSix
#print axioms triplingAgreement_of_discountedProtectedPure
#print axioms triplingAgreement_of_dividedAffineCofactorPath
#print axioms triplingClockFortyThreeShallowLanding
#print axioms triplingAgreement_of_clockFortyThreeShallow

end CollatzConjecture
