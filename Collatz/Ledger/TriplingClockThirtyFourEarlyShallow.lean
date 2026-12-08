import Collatz.Ledger.TriplingClockThirtyFiveEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 700

private theorem clock34EarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock34EarlyAvoid {c m n r : ℕ} (hm : n ∣ m) (hr : c % n ≠ r % n) :
    c % m ≠ r := by
  intro he
  have hh := congrArg (fun x : ℕ => x % n) he
  rw [Nat.mod_mod_of_dvd _ hm] at hh
  exact hr hh

private theorem clock34EarlyNineteenPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b H m v : ℕ} (hv : Odd v) (hH : 4 ≤ H)
    (h1 : (19 + 2 ^ H * (3 ^ m * v)) % 81 ≠ 1)
    (h17 : (19 + 2 ^ H * (3 ^ m * v)) % 81 ≠ 64)
    (hprice : (20 + 2 ^ H * 3 ^ m) * v ≤ b) :
    W (19 + 2 ^ H * (3 ^ m * v)) < W b := by
  let c := 19 + 2 ^ H * (3 ^ m * v)
  have h16 : c % 16 = 3 := by
    obtain ⟨k, hk⟩ := (show 16 ∣ (2 : ℕ) ^ H from Nat.pow_dvd_pow 2 hH)
    dsimp only [c]
    rw [hk, mul_assoc, Nat.add_mul_mod_self_left]
  have avoid (m r : ℕ) (hm : 16 ∣ m) (hr : r % 16 ≠ 3) : c % m ≠ r :=
    clock34EarlyAvoid hm (by rw [h16]; exact Ne.symm hr)
  have h4 : c % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16), h16]
    decide
  have ht1 := clock34EarlyAvoid (c := c) (r := 1) (by decide : 81 ∣ 4782969) h1
  have ht17 := clock34EarlyAvoid (c := c) (r := 4782952) (by decide : 81 ∣ 4782969) h17
  have hlight : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, avoid 8192 2031 (by decide) (by decide),
      avoid 16 1 (by decide) (by decide), ht1, ht17,
      avoid 1099511627776 1099511627759 (by decide) (by decide),
      avoid 1099511627776 1099511627768 (by decide) (by decide),
      avoid 1099511627776 1099511627775 (by decide) (by decide),
      avoid 1099511627776 0 (by decide) (by decide), ite_false, one_mul]
  have hweight := hW.2.2 c hlight (Or.inl h4) (avoid 262144 194543 (by decide) (by decide))
  have hsize : c ≤ (19 + 2 ^ H * 3 ^ m) * v := by
    dsimp only [c]
    rw [add_mul, mul_assoc]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  have hlt := hsize.trans_lt (Nat.mul_lt_mul_of_pos_right
    (by omega : 19 + 2 ^ H * 3 ^ m < 20 + 2 ^ H * 3 ^ m) hv.pos)
  exact hweight.trans_lt (hlt.trans_le (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))

private theorem clock34EarlyNineteenLarge {m H v : ℕ} (hm : 3 ≤ m) :
    (19 + 2 ^ H * (3 ^ m * v)) % 81 ≠ 1 ∧
      (19 + 2 ^ H * (3 ^ m * v)) % 81 ≠ 64 := by
  obtain ⟨k, hk⟩ := (show 27 ∣ (3 : ℕ) ^ m from Nat.pow_dvd_pow 3 hm)
  have h27 : (19 + 2 ^ H * (3 ^ m * v)) % 27 = 19 := by
    rw [hk, show 19 + 2 ^ H * (27 * k * v) = 19 + 27 * (2 ^ H * (k * v)) by ring,
      Nat.add_mul_mod_self_left]
  exact ⟨clock34EarlyAvoid (by decide : 27 ∣ 81) (by rw [h27]; decide),
    clock34EarlyAvoid (by decide : 27 ∣ 81) (by rw [h27]; decide)⟩

private theorem clock34EarlyNineteenSmallTable : ∀ r : Fin 9, r.val ≠ 4 → r.val ≠ 8 →
    (19 + 2 ^ 14 * (9 * r.val)) % 81 ≠ 1 ∧ (19 + 2 ^ 14 * (9 * r.val)) % 81 ≠ 64 := by decide

private theorem clock34EarlyNineteenSmall {v : ℕ} (h4 : v % 9 ≠ 4) (h8 : v % 9 ≠ 8) :
    (19 + 2 ^ 14 * (3 ^ 2 * v)) % 81 ≠ 1 ∧ (19 + 2 ^ 14 * (3 ^ 2 * v)) % 81 ≠ 64 := by
  have hv : Nat.ModEq 9 v (v % 9) := (Nat.mod_mod v 9).symm
  have hm : (19 + 2 ^ 14 * (3 ^ 2 * v)) % 81 = (19 + 2 ^ 14 * (9 * (v % 9))) % 81 := by
    change Nat.ModEq (9 * 9) (19 + 2 ^ 14 * (9 * v)) (19 + 2 ^ 14 * (9 * (v % 9)))
    exact ((hv.mul_left' 9).mul_left (2 ^ 14)).add_left 19
  rw [hm]
  exact clock34EarlyNineteenSmallTable ⟨v % 9, Nat.mod_lt _ (by decide)⟩ h4 h8

/-- One less bit than the even 19/170 bridge keeps the lower reference at 2
and gives the pure and mixed labels of the same index. -/
theorem triplingPositive_nineteenShortBridge {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b m v : ℕ} (hm : 2 ≤ m) (hv : Odd v)
    (hprice : W (19 + 2 ^ 13 * (3 ^ m * v)) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ (m + 4) * v) ↔ P (2 + 3 ^ (m + 6) * v) := by
  let c := 19 + 2 ^ 13 * (3 ^ m * v)
  have hc : 0 < c := by dsimp [c]; omega
  have hmod : c % 9 = 1 := by
    obtain ⟨k, hk⟩ := (show 9 ∣ (3 : ℕ) ^ m from Nat.pow_dvd_pow 3 hm)
    dsimp only [c]
    rw [hk, show 19 + 2 ^ 13 * (9 * k * v) = 19 + 9 * (2 ^ 13 * (k * v)) by ring,
      Nat.add_mul_mod_self_left]
  have hleft : shortcutStep^[13] c = 2 + 3 ^ (m + 6) * v := by
    dsimp only [c]
    rw [shortcutIterate_add_pow, show shortcutStep^[13] 19 = 2 by decide,
      show shortcutSlope 13 19 = 3 ^ 6 by decide, pow_add]
    ring
  have hq : 9 * c - 1 = 170 + 2 ^ 13 * (3 ^ (m + 2) * v) := by
    have h : 9 * c = 171 + 2 ^ 13 * (3 ^ (m + 2) * v) := by
      dsimp only [c]
      rw [pow_add]
      ring
    rw [h]
    omega
  have hright : shortcutStep^[13] (9 * c - 1) = 1 + 3 ^ (m + 5) * v := by
    rw [hq, shortcutIterate_add_pow, show shortcutStep^[13] 170 = 1 by decide,
      show shortcutSlope 13 170 = 3 ^ 3 by decide, pow_add, pow_add]
    ring
  have h := triplingRationalBridgePhase hp (X := v) (n := 0) (E := m + 5) (i := m + 4) hv (by omega)
  have hlabel : P (1 + 3 ^ (m + 5) * v) ↔ P (3 ^ (m + 4) * v) := by
    simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using h
  exact hlabel.symm.trans ((clock34EarlyLabel hp hright).symm.trans
    ((hbelow c hc hmod hprice).symm.trans (clock34EarlyLabel hp hleft)))

def triplingPositiveNineteenMixedWindowPrice (z : ℕ) : ℕ := 20 + 2 ^ 13 * 3 ^ (z - 4)

/-- An interval of mixed phases uses two shorter 19/170 comparisons per step.
Only index six needs a ternary exclusion. -/
theorem triplingPositive_mixedWindowFromNineteen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v a z : ℕ} (hv : Odd v) (ha : 6 ≤ a) (haz : a ≤ z)
    (hguard : 7 ≤ a ∨ (v % 9 ≠ 4 ∧ v % 9 ≠ 8))
    (hprice : triplingPositiveNineteenMixedWindowPrice z * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ (a + 2) * v) ↔ P (2 + 3 ^ (z + 2) * v) := by
  have hstep (i : ℕ) (hai : a ≤ i) (hiz : i < z) :
      P (2 + 3 ^ (i + 2) * v) ↔ P (2 + 3 ^ (i + 3) * v) := by
    let m := i - 4
    let n := i - 3
    have hm : 2 ≤ m := by dsimp [m]; omega
    have hn : 3 ≤ n := by dsimp [n]; omega
    have hs : (19 + 2 ^ 14 * (3 ^ m * v)) % 81 ≠ 1 ∧
        (19 + 2 ^ 14 * (3 ^ m * v)) % 81 ≠ 64 := by
      by_cases h : 3 ≤ m
      · exact clock34EarlyNineteenLarge h
      · have hm2 : m = 2 := by omega
        rw [hm2]
        have hres : v % 9 ≠ 4 ∧ v % 9 ≠ 8 := by
          rcases hguard with hl | hr
          · dsimp [m] at hm2
            omega
          · exact hr
        exact clock34EarlyNineteenSmall hres.1 hres.2
    have hl := clock34EarlyNineteenLarge (H := 13) (v := v) hn
    have hpow : (3 : ℕ) ^ n ≤ 3 ^ (z - 4) :=
      Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by dsimp [n]; omega)
    have hcoef : (2 : ℕ) ^ 14 * 3 ^ m ≤ 2 ^ 13 * 3 ^ (z - 4) := by
      calc
        2 ^ 14 * 3 ^ m ≤ 2 ^ 13 * (3 * 3 ^ m) := by
          rw [show (2 : ℕ) ^ 14 = 2 ^ 13 * 2 by decide, mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
        _ = 2 ^ 13 * 3 ^ n := by
          rw [show n = m + 1 by dsimp [m, n]; omega, pow_succ]
          ring
        _ ≤ 2 ^ 13 * 3 ^ (z - 4) := Nat.mul_le_mul_left _ hpow
    have hfirst := triplingPositive_nineteenBridge hp hm (by decide : (0 : ℕ) ≤ 1) hv
      (clock34EarlyNineteenPrice hW hv (by decide : 4 ≤ 14) hs.1 hs.2
        ((Nat.mul_le_mul_right v (Nat.add_le_add_left hcoef 20)).trans hprice)) hbelow
    have hsecond := triplingPositive_nineteenShortBridge hp (by omega : 2 ≤ n) hv
      (clock34EarlyNineteenPrice hW hv (by decide : 4 ≤ 13) hl.1 hl.2
        ((Nat.mul_le_mul_right v (Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ 13) hpow) 20)).trans hprice))
      hbelow
    have hf : P (2 + 3 ^ (i + 2) * v) ↔ P (3 ^ (i + 1) * v) := by
      simpa only [triplingMixedPhaseLabel, one_ne_zero, ite_false, ite_true,
        show (1 : ℕ) - 0 = 1 by decide, Nat.add_zero, show m + 4 + 2 = i + 2 by dsimp [m]; omega,
        show m + 5 = i + 1 by dsimp [m]; omega] using hfirst.symm
    have hg : P (3 ^ (i + 1) * v) ↔ P (2 + 3 ^ (i + 3) * v) := by
      simpa only [show n + 4 = i + 1 by dsimp [n]; omega, show n + 6 = i + 3 by dsimp [n]; omega] using hsecond
    exact hf.trans hg
  have hpath (k : ℕ) (hk : a + k ≤ z) : P (2 + 3 ^ (a + 2) * v) ↔ P (2 + 3 ^ (a + k + 2) * v) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show a + (k + 1) + 2 = a + k + 3 by omega]
      exact (ih (by omega)).trans (hstep (a + k) (by omega) (by omega))
  simpa only [Nat.add_sub_of_le haz] using hpath (z - a) (by omega)

private def clock34EarlySecondNineFamily : TriplingAffineCofactorFamily :=
  ⟨162, 5, 2 ^ 28, 1, 0, 9, 0⟩

private theorem clock34EarlySecondNineChecked :
    (⟨0, 0, [
    ⟨1539, 6, 0, 4, true, 1, 6, true⟩,
    ⟨2997, 7, 0, 4, false, 4, 5, true⟩,
    ⟨5913, 8, 0, 4, false, 2, 3, true⟩,
    ⟨2943, 7, 0, 3, false, 2, 1, true⟩,
    ⟨46737, 11, 0, 4, false, 5, 9, true⟩,
    ⟨5841, 8, 0, 2, false, 3, 0, true⟩,
    ⟨23112, 10, 0, 3, false, 7, 9, false⟩,
    ⟨271, 2, 1, 0, true, 8, 0, true⟩,
    ⟨181, 3, 0, 0, true, 1, 2, true⟩],
      (3, 1)⟩ : TriplingAffineCofactorChart).checked clock34EarlySecondNineFamily = true := by decide

private theorem clock34EarlySecondNineComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 5) (hprice : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (9 * v) := by
  simpa only [clock34EarlySecondNineFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock34EarlySecondNineChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock34EarlyThirdNineFamily : TriplingAffineCofactorFamily :=
  ⟨486, 401, 2 ^ 29, 1, 0, 9, 0⟩

private theorem clock34EarlyThirdNineChecked :
    (⟨0, 0, [
    ⟨77058, 7, 0, 3, true, 1, 7, false⟩,
    ⟨2464101, 12, 0, 4, false, 5, 10, true⟩,
    ⟨4928121, 13, 0, 4, false, 2, 3, true⟩,
    ⟨9856161, 14, 0, 4, false, 2, 3, true⟩,
    ⟨4928067, 13, 0, 3, false, 2, 1, true⟩,
    ⟨153990, 8, 0, 2, false, 10, 5, false⟩,
    ⟨14437, 3, 1, 0, true, 7, 2, true⟩],
      (3, 1)⟩ : TriplingAffineCofactorChart).checked clock34EarlyThirdNineFamily = true := by decide

private theorem clock34EarlyThirdNineComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 401) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (9 * v) := by
  simpa only [clock34EarlyThirdNineFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock34EarlyThirdNineChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock34EarlyThirdUpperEvenFamily : TriplingAffineCofactorFamily :=
  ⟨972, 347, 2 ^ 29, 1, 0, 3 ^ 6, 2⟩

private theorem clock34EarlyThirdUpperEvenChecked :
    (⟨0, 0, [
    ⟨532989, 11, 0, 2, false, 0, 9, true⟩,
    ⟨1065969, 12, 0, 2, false, 2, 3, true⟩,
    ⟨532980, 11, 0, 4, true, 12, 11, true⟩,
    ⟨33318, 7, 0, 3, false, 4, 0, false⟩,
    ⟨133254, 9, 0, 2, false, 0, 2, true⟩,
    ⟨4263948, 14, 0, 3, false, 3, 8, true⟩],
      (12, 0)⟩ : TriplingAffineCofactorChart).checked clock34EarlyThirdUpperEvenFamily = true := by decide

private theorem clock34EarlyThirdUpperEvenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 347) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 6 * v) := by
  simpa only [clock34EarlyThirdUpperEvenFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock34EarlyThirdUpperEvenChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock34EarlyThirdUpperOddFamily : TriplingAffineCofactorFamily :=
  ⟨972, 833, 2 ^ 29, 1, 0, 3 ^ 6, 2⟩

private theorem clock34EarlyThirdUpperOddChecked :
    (⟨0, 0, [
    ⟨1279485, 11, 0, 2, false, 0, 9, true⟩,
    ⟨20471706, 15, 0, 2, false, 2, 6, false⟩,
    ⟨1279476, 11, 0, 4, true, 15, 11, true⟩,
    ⟨79974, 7, 0, 3, false, 4, 0, false⟩,
    ⟨319878, 9, 0, 2, false, 0, 2, true⟩,
    ⟨10235916, 14, 0, 3, false, 3, 8, true⟩],
      (12, 0)⟩ : TriplingAffineCofactorChart).checked clock34EarlyThirdUpperOddFamily = true := by decide

private theorem clock34EarlyThirdUpperOddComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 833) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 6 * v) := by
  simpa only [clock34EarlyThirdUpperOddFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock34EarlyThirdUpperOddChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock34EarlyFourthFamily : TriplingAffineCofactorFamily :=
  ⟨162, 131, 2 ^ 27, 1, 0, 3 ^ 6, 2⟩

private theorem clock34EarlyFourthChecked :
    (⟨0, 0, [
    ⟨1207305, 11, 0, 4, true, 0, 10, true⟩,
    ⟨301833, 9, 0, 3, false, 2, 0, true⟩,
    ⟨1207314, 11, 0, 2, false, 0, 2, false⟩],
      (10, 0)⟩ : TriplingAffineCofactorChart).checked clock34EarlyFourthFamily = true := by decide

private theorem clock34EarlyFourthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 131) (hprice : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 6 * v) := by
  simpa only [clock34EarlyFourthFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock34EarlyFourthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock34EarlyFourToSixFamily : TriplingAffineCofactorFamily :=
  ⟨162, 131, 2 ^ 17, 3 ^ 6, 2, 3 ^ 8, 2⟩

private theorem clock34EarlyFourToSixChecked :
    (⟨0, 0, [
    ⟨19316826, 15, 0, 3, false, 0, 14, false⟩,
    ⟨38633526, 16, 0, 2, false, 12, 13, false⟩,
    ⟨9658387, 14, 0, 0, true, 10, 8, false⟩],
      (13, 0)⟩ : TriplingAffineCofactorChart).checked clock34EarlyFourToSixFamily = true := by decide

private theorem clock34EarlyFourToSixComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 131) (hprice : 2 ^ 17 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 6 * v) ↔ P (2 + 3 ^ 8 * v) := by
  simpa only [clock34EarlyFourToSixFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock34EarlyFourToSixChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock34EarlyFromPureFour23Family : TriplingAffineCofactorFamily :=
  ⟨54, 23, 2 ^ 17, 3 ^ 4, 0, 3 ^ 8, 2⟩

private theorem clock34EarlyFromPureFour23Checked :
    (⟨0, 0, [
    ⟨635940, 11, 0, 2, false, 1, 11, false⟩,
    ⟨2543652, 13, 0, 2, false, 9, 11, false⟩,
    ⟨5087289, 14, 0, 1, true, 9, 10, false⟩],
      (13, 0)⟩ : TriplingAffineCofactorChart).checked clock34EarlyFromPureFour23Family = true := by decide

private theorem clock34EarlyFromPureFour23Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 23) (hprice : 2 ^ 17 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 4 * v) ↔ P (2 + 3 ^ 8 * v) := by
  simpa only [clock34EarlyFromPureFour23Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock34EarlyFromPureFour23Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock34EarlyFromPureFour5Family : TriplingAffineCofactorFamily :=
  ⟨54, 5, 2 ^ 17, 3 ^ 4, 0, 3 ^ 8, 2⟩

private theorem clock34EarlyFromPureFour5Checked :
    (⟨0, 0, [
    ⟨138276, 11, 0, 2, false, 1, 11, false⟩,
    ⟨552996, 13, 0, 2, false, 9, 11, false⟩,
    ⟨1105977, 14, 0, 1, true, 9, 10, false⟩],
      (13, 0)⟩ : TriplingAffineCofactorChart).checked clock34EarlyFromPureFour5Family = true := by decide

private theorem clock34EarlyFromPureFour5Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 5) (hprice : 2 ^ 17 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 4 * v) ↔ P (2 + 3 ^ 8 * v) := by
  simpa only [clock34EarlyFromPureFour5Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock34EarlyFromPureFour5Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock34EarlySeventhFamily : TriplingAffineCofactorFamily :=
  ⟨4374, 4181, 2 ^ 18, 1, 0, 3 ^ 8, 2⟩

private theorem clock34EarlySeventhChecked :
    (⟨0, 0, [
    ⟨535168, 8, 1, 0, false, 0, 7, false⟩,
    ⟨22833828, 15, 0, 2, true, 0, 7, false⟩,
    ⟨5845462956, 23, 0, 3, false, 3, 11, false⟩,
    ⟨51376132, 13, 2, 0, false, 19, 9, false⟩,
    ⟨730682722, 20, 0, 0, false, 9, 16, false⟩],
      (19, 0)⟩ : TriplingAffineCofactorChart).checked clock34EarlySeventhFamily = true := by decide

private theorem clock34EarlySeventhComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 4181) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 8 * v) := by
  simpa only [clock34EarlySeventhFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock34EarlySeventhChecked hr
      (Nat.mod_one _).symm hprice hbelow

def triplingClockThirtyFourEarlyShallowExponent (D : ℕ) : ℕ :=
  if D = 2 then 16 else if D = 3 then 15 else if D ≤ 5 then 13 else
    if D = 6 then 12 else if D ≤ 8 then 10 else if D = 9 then 9 else 8

def triplingClockThirtyFourEarlyShallowPrice (D : ℕ) : ℕ :=
  if D ≤ 3 then 2 ^ 29 else if D ≤ 6 then 2 ^ 27 else 2 ^ 20

private theorem clock34EarlyLowResidue {d D u v r : ℕ}
    (hshape : 3 ^ D * u = 1 + 2 ^ 34 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hr : r < 2 * 3 ^ (D + 2)) (hrodd : Odd r)
    (hcop : Nat.Coprime (3 ^ (D + 2)) (2 ^ (d + 34))) (hcop₂ : Nat.Coprime 2 (3 ^ (D + 2)))
    (htest : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 34) * r) (3 ^ D)) :
    v % (2 * 3 ^ (D + 2)) = r := by
  let k := (2 ^ d * u) / 9
  have hu : 2 ^ d * u = 1 + 9 * k := by
    dsimp [k]
    rw [← hadm]
    exact (Nat.mod_add_div _ _).symm
  have hprod : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 34) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  have hm : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 34) * v) (3 ^ D) := by
    change (2 ^ d + 2 ^ (d + 34) * v) % (3 ^ (D + 2)) = 3 ^ D % (3 ^ (D + 2))
    rw [← hprod, hu, show 3 ^ D * (1 + 9 * k) = 3 ^ D + 3 ^ (D + 2) * k by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left]
  have hternary := (Nat.ModEq.add_left_cancel' (2 ^ d) (hm.trans htest.symm)).cancel_left_of_coprime hcop
  have hparity : Nat.ModEq 2 v r := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hrodd).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop₂).mp ⟨hparity, hternary⟩
  change v % (2 * 3 ^ (D + 2)) = r % (2 * 3 ^ (D + 2)) at hboth
  rwa [Nat.mod_eq_of_lt hr] at hboth

private theorem clock34EarlyThirdUpperSplit {v : ℕ} (hr : v % 486 = 347) :
    v % 972 = 347 ∨ v % 972 = 833 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 972)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 972)
  omega

private theorem clock34EarlyBudgetCheck : ∀ D : Fin 11, 2 ≤ D.val →
    3 ^ D.val * triplingClockThirtyFourEarlyShallowPrice D.val ≤ 2 ^ (D.val - 3 + 34) := by decide

theorem triplingClockThirtyFourEarlyShallowBudget {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 34 * v) :
    triplingClockThirtyFourEarlyShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock34EarlyBudgetCheck ⟨D, by omega⟩ hlo
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D - 3 + 34 ≤ d + 34))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 34) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock34EarlySmallWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v a z : ℕ} (hv : Odd v) (ha : 4 ≤ a) (haz : a < z)
    (hprice : (1048576 * triplingPositiveSmallPhaseBase 1 (z - 1) + 1) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel v (a / 2) (a % 2)) ↔ P (triplingMixedPhaseLabel v (z / 2) (z % 2)) := by
  have hsize : triplingPositiveSmallPhaseBase v (z - 1) ≤ triplingPositiveSmallPhaseBase 1 (z - 1) * v := by
    unfold triplingPositiveSmallPhaseBase
    rw [mul_one, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add hv.pos le_rfl
  have hcap : 1048576 * triplingPositiveSmallPhaseBase v (z - 1) < W b := by
    refine (Nat.mul_le_mul_left _ hsize).trans_lt ?_
    rw [← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hv.pos).trans_le
      (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  exact triplingPositive_smallPhaseCapWindow hp hW.2.1 hv ha haz hcap hbelow

private theorem clock34EarlyFromNine {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (9 * v) ↔ P (3 ^ 4 * v) :=
  clock34EarlySmallWindow hp hW (a := 4) (z := 8) hv (by decide) (by decide)
    ((Nat.mul_le_mul_right v
      (by decide : 1048576 * triplingPositiveSmallPhaseBase 1 (8 - 1) + 1 ≤ 2 ^ 29)).trans hprice)
    hbelow

private theorem clock34EarlyThirdFromFour {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 + 3 ^ 6 * v) ↔ P (3 ^ 4 * v) := by
  have h : P (3 ^ 4 * v) ↔ P (2 + 3 ^ 6 * v) :=
    clock34EarlySmallWindow hp hW (a := 8) (z := 9) hv (by decide) (by decide)
      ((Nat.mul_le_mul_right v
        (by decide : 1048576 * triplingPositiveSmallPhaseBase 1 (9 - 1) + 1 ≤ 2 ^ 29)).trans hprice)
      hbelow
  exact h.symm

theorem triplingClockThirtyFourEarlyShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 34 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockThirtyFourEarlyShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + 3 ^ triplingClockThirtyFourEarlyShallowExponent D * v) := by
  have h18 : v % 18 = 5 :=
    triplingUpperCofactorResidue (m := 2) (r := 5) hlo (by decide) hshape hv (by decide)
  have h9 : v % 9 = 5 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 18), h18]
  have hguard : 7 ≤ 6 ∨ (v % 9 ≠ 4 ∧ v % 9 ≠ 8) := by rw [h9]; decide
  have finish (z : ℕ) (hz : 6 ≤ z) (hbudget : triplingPositiveNineteenMixedWindowPrice z * v ≤ b)
      (hin : P v ↔ P (2 + 3 ^ 8 * v)) : P v ↔ P (2 + 3 ^ (z + 2) * v) :=
    hin.trans (triplingPositive_mixedWindowFromNineteen hp hW hv (by decide) hz hguard hbudget hbelow)
  by_cases h2 : D = 2
  · subst D
    have hd : d = 0 := by omega
    subst d
    have hr : v % 162 = 5 := clock34EarlyLowResidue (r := 5) hshape hadm hv
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hr54 : v % 54 = 5 := by
      rw [← Nat.mod_mod_of_dvd v (by decide : 54 ∣ 162), hr]
    have hraw : 2 ^ 29 * v ≤ b := hprice
    have hn := clock34EarlySecondNineComparison hp hW hr
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 28 ≤ 2 ^ 29)).trans hraw) hbelow
    have h4 := hn.trans (clock34EarlyFromNine hp hW hv hraw hbelow)
    have h6 := h4.trans (clock34EarlyFromPureFour5Comparison hp hW hr54
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 17 ≤ 2 ^ 29)).trans hraw) hbelow)
    exact finish 14 (by decide)
      ((Nat.mul_le_mul_right v (by decide : triplingPositiveNineteenMixedWindowPrice 14 ≤ 2 ^ 29)).trans hraw)
      h6
  have hr54 : v % 54 = 23 :=
    triplingUpperCofactorResidue (m := 3) (r := 23) (by omega) (by decide) hshape hv (by decide)
  by_cases h3 : D = 3
  · subst D
    have hraw : 2 ^ 29 * v ≤ b := hprice
    have h4 : P v ↔ P (3 ^ 4 * v) := by
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      · have hr : v % 486 = 401 := clock34EarlyLowResidue (r := 401) hshape hadm hv
          (by decide) (by decide) (by decide) (by decide) (by decide)
        exact (clock34EarlyThirdNineComparison hp hW hr hraw hbelow).trans
          (clock34EarlyFromNine hp hW hv hraw hbelow)
      · have hr : v % 486 = 347 := clock34EarlyLowResidue (r := 347) hshape hadm hv
          (by decide) (by decide) (by decide) (by decide) (by decide)
        have hm4 : P v ↔ P (2 + 3 ^ 6 * v) := by
          rcases clock34EarlyThirdUpperSplit hr with he | he
          · exact clock34EarlyThirdUpperEvenComparison hp hW he hraw hbelow
          · exact clock34EarlyThirdUpperOddComparison hp hW he hraw hbelow
        exact hm4.trans (clock34EarlyThirdFromFour hp hW hv hraw hbelow)
    have h6 := h4.trans (clock34EarlyFromPureFour23Comparison hp hW hr54
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 17 ≤ 2 ^ 29)).trans hraw) hbelow)
    exact finish 13 (by decide)
      ((Nat.mul_le_mul_right v (by decide : triplingPositiveNineteenMixedWindowPrice 13 ≤ 2 ^ 29)).trans hraw)
      h6
  have hgt : ¬ D ≤ 3 := by omega
  by_cases h6 : D ≤ 6
  · have hr : v % 162 = 131 :=
      triplingUpperCofactorResidue (m := 4) (r := 131) (by omega) (by decide) hshape hv (by decide)
    have hraw : 2 ^ 27 * v ≤ b := by
      simpa only [triplingClockThirtyFourEarlyShallowPrice, ite_eq_right hgt, ite_eq_left h6] using hprice
    have h4 := clock34EarlyFourthComparison hp hW hr hraw hbelow
    have hmid := h4.trans (clock34EarlyFourToSixComparison hp hW hr
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 17 ≤ 2 ^ 27)).trans hraw) hbelow)
    have h10 := finish 10 (by decide)
      ((Nat.mul_le_mul_right v (by decide : triplingPositiveNineteenMixedWindowPrice 10 ≤ 2 ^ 27)).trans hraw)
      hmid
    have h11 := finish 11 (by decide)
      ((Nat.mul_le_mul_right v (by decide : triplingPositiveNineteenMixedWindowPrice 11 ≤ 2 ^ 27)).trans hraw)
      hmid
    rcases (show D = 4 ∨ D = 5 ∨ D = 6 by omega) with rfl | rfl | rfl
    · exact h11
    · exact h11
    · exact h10
  have hr : v % 4374 = 4181 :=
    triplingUpperCofactorResidue (m := 7) (r := 4181) (by omega) (by decide) hshape hv (by decide)
  have hraw : 2 ^ 20 * v ≤ b := by
    simpa only [triplingClockThirtyFourEarlyShallowPrice, ite_eq_right hgt, ite_eq_right h6] using hprice
  have hmid := clock34EarlySeventhComparison hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 18 ≤ 2 ^ 20)).trans hraw) hbelow
  have h7 := finish 7 (by decide)
    ((Nat.mul_le_mul_right v (by decide : triplingPositiveNineteenMixedWindowPrice 7 ≤ 2 ^ 20)).trans hraw)
    hmid
  have h8 := finish 8 (by decide)
    ((Nat.mul_le_mul_right v (by decide : triplingPositiveNineteenMixedWindowPrice 8 ≤ 2 ^ 20)).trans hraw)
    hmid
  rcases (show D = 7 ∨ D = 8 ∨ D = 9 ∨ D = 10 by omega) with rfl | rfl | rfl | rfl
  · exact h8
  · exact h8
  · exact h7
  · exact hmid

private theorem clock34EarlyReference : ∀ D : Fin 11, 2 ≤ D.val →
    TriplingScaledClockReplay D.val 34 0 (triplingClockThirtyFourEarlyShallowExponent D.val) 2 1 := by decide

theorem triplingClockThirtyFourEarlyShallowLanding {D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hshape : 3 ^ D * u = 1 + 2 ^ 34 * v) :
    shortcutStep^[34] u = 2 + 3 ^ triplingClockThirtyFourEarlyShallowExponent D * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (34 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hland, hodds⟩ := clock34EarlyReference ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (Nat.zero_le D) hx hland hodds

theorem triplingAgreement_of_clockThirtyFourEarlyShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 34 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hshape
    omega
  have hleft := (clock34EarlyLabel hp (shortcutFork_halvings d u)).trans
    (clock34EarlyLabel hp (triplingClockThirtyFourEarlyShallowLanding hlo hhi hshape))
  have hcmp := triplingClockThirtyFourEarlyShallowComparison hp hW hlo hhi hphase hshape hv hadm
    (triplingClockThirtyFourEarlyShallowBudget hlo hhi hphase hshape) hbelow
  exact hleft.trans (hcmp.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 34) hphase hshape).symm)

#print axioms triplingPositive_nineteenShortBridge
#print axioms triplingPositive_mixedWindowFromNineteen
#print axioms triplingClockThirtyFourEarlyShallowBudget
#print axioms triplingClockThirtyFourEarlyShallowComparison
#print axioms triplingClockThirtyFourEarlyShallowLanding
#print axioms triplingAgreement_of_clockThirtyFourEarlyShallow

end CollatzConjecture
