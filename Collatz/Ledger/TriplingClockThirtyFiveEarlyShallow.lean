import Collatz.Ledger.TriplingClockThirtyNineEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 700

def triplingPositiveNineteenBase (m e v : ℕ) : ℕ :=
  19 + 2 ^ (14 + e) * (3 ^ m * v)

private theorem clock35ModAvoid {c m n r : ℕ} (hm : n ∣ m) (hr : c % n ≠ r % n) :
    c % m ≠ r := by
  intro he
  have hh := congrArg (fun x : ℕ => x % n) he
  rw [Nat.mod_mod_of_dvd _ hm] at hh
  exact hr hh

private theorem clock35NineteenWeight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h16 : c % 16 = 3) (h1 : c % 81 ≠ 1) (h17 : c % 81 ≠ 64) : W c = c := by
  have avoid (m r : ℕ) (hm : 16 ∣ m) (hr : r % 16 ≠ 3) : c % m ≠ r :=
    clock35ModAvoid hm (by rw [h16]; exact Ne.symm hr)
  have h4 : c % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16), h16]
    decide
  have ht1 := clock35ModAvoid (c := c) (r := 1) (by decide : 81 ∣ 4782969) h1
  have ht17 := clock35ModAvoid (c := c) (r := 4782952) (by decide : 81 ∣ 4782969) h17
  have hlight : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, avoid 8192 2031 (by decide) (by decide),
      avoid 16 1 (by decide) (by decide), ht1, ht17,
      avoid 1099511627776 1099511627759 (by decide) (by decide),
      avoid 1099511627776 1099511627768 (by decide) (by decide),
      avoid 1099511627776 1099511627775 (by decide) (by decide),
      avoid 1099511627776 0 (by decide) (by decide), ite_false, one_mul]
  exact le_antisymm (hW.2.2 c hlight (Or.inl h4) (avoid 262144 194543 (by decide) (by decide)))
    ((extendedTriplingWeight_ge c).trans (hW.1 c))

private theorem clock35NineteenLargeGuard {m e v : ℕ} (hm : 3 ≤ m) :
    triplingPositiveNineteenBase m e v % 81 ≠ 1 ∧
      triplingPositiveNineteenBase m e v % 81 ≠ 64 := by
  obtain ⟨k, hk⟩ := (show 27 ∣ (3 : ℕ) ^ m from Nat.pow_dvd_pow 3 hm)
  have h27 : triplingPositiveNineteenBase m e v % 27 = 19 := by
    rw [triplingPositiveNineteenBase, hk, show
      19 + 2 ^ (14 + e) * (27 * k * v) = 19 + 27 * (2 ^ (14 + e) * (k * v)) by ring,
      Nat.add_mul_mod_self_left]
  exact ⟨clock35ModAvoid (by decide : 27 ∣ 81) (by rw [h27]; decide),
    clock35ModAvoid (by decide : 27 ∣ 81) (by rw [h27]; decide)⟩

private theorem clock35NineteenGuardTable : ∀ e : Fin 2, ∀ r : Fin 9,
    r.val ≠ 4 → r.val ≠ (if e.val = 0 then 8 else 2) →
      triplingPositiveNineteenBase 2 e.val r.val % 81 ≠ 1 ∧
        triplingPositiveNineteenBase 2 e.val r.val % 81 ≠ 64 := by decide

private theorem clock35NineteenSmallGuard {e v : ℕ} (he : e ≤ 1)
    (h4 : v % 9 ≠ 4) (hOther : v % 9 ≠ (if e = 0 then 8 else 2)) :
    triplingPositiveNineteenBase 2 e v % 81 ≠ 1 ∧
      triplingPositiveNineteenBase 2 e v % 81 ≠ 64 := by
  have hm : triplingPositiveNineteenBase 2 e v % 81 = triplingPositiveNineteenBase 2 e (v % 9) % 81 := by
    have hv : Nat.ModEq 9 v (v % 9) := (Nat.mod_mod v 9).symm
    change Nat.ModEq (9 * 9) (19 + 2 ^ (14 + e) * (9 * v))
      (19 + 2 ^ (14 + e) * (9 * (v % 9)))
    exact ((hv.mul_left' 9).mul_left (2 ^ (14 + e))).add_left 19
  rw [hm]
  exact clock35NineteenGuardTable ⟨e, by omega⟩ ⟨v % 9, Nat.mod_lt _ (by decide)⟩ h4 hOther

private theorem clock35NineteenPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b m e v : ℕ} (hv : Odd v) (h1 : triplingPositiveNineteenBase m e v % 81 ≠ 1)
    (h17 : triplingPositiveNineteenBase m e v % 81 ≠ 64)
    (hprice : (20 + 2 ^ (14 + e) * 3 ^ m) * v ≤ b) :
    W (triplingPositiveNineteenBase m e v) < W b := by
  let c := triplingPositiveNineteenBase m e v
  have h16 : c % 16 = 3 := by
    obtain ⟨k, hk⟩ :=
      (show 16 ∣ (2 : ℕ) ^ (14 + e) from Nat.pow_dvd_pow 2 (by omega : 4 ≤ 14 + e))
    dsimp only [c, triplingPositiveNineteenBase]
    rw [hk, mul_assoc, Nat.add_mul_mod_self_left]
  have hweight := clock35NineteenWeight hW h16 h1 h17
  have hsize : c ≤ (19 + 2 ^ (14 + e) * 3 ^ m) * v := by
    dsimp only [c, triplingPositiveNineteenBase]
    rw [add_mul, mul_assoc]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  have hlt := hsize.trans_lt (Nat.mul_lt_mul_of_pos_right
    (by omega : 19 + 2 ^ (14 + e) * 3 ^ m < 20 + 2 ^ (14 + e) * 3 ^ m) hv.pos)
  exact hweight.le.trans_lt (hlt.trans_le (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))

/-- The references 19 and 170 switch parity, with a one-index decrease on the even lift. -/
theorem triplingPositive_nineteenBridge {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b m e v : ℕ} (hm : 2 ≤ m) (he : e ≤ 1) (hv : Odd v)
    (hprice : W (triplingPositiveNineteenBase m e v) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel v (m + 5) e) ↔ P (triplingMixedPhaseLabel v (m + 4 + e) (1 - e)) := by
  have hmod : triplingPositiveNineteenBase m e v % 9 = 1 := by
    obtain ⟨k, hk⟩ := (show 9 ∣ (3 : ℕ) ^ m from Nat.pow_dvd_pow 3 hm)
    rw [triplingPositiveNineteenBase, hk,
      show 19 + 2 ^ (14 + e) * (9 * k * v) = 19 + 9 * (2 ^ (14 + e) * (k * v)) by ring,
      Nat.add_mul_mod_self_left]
  exact triplingPositive_mixedAnchorBridge hp (A := 19) (H := 14 + e) (m := m)
    (l := 14) (r := 9) (ol := 6) (or := 1) (kl := 0) (kr := 2 + e)
    (il := m + 5) (ir := m + 4 + e) (el := e) (er := 1 - e) (by decide) hv he (by omega)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    hmod hprice hbelow

def triplingPositiveNineteenWindowPrice (z : ℕ) : ℕ := 20 + 2 ^ 14 * 3 ^ (z - 5)

/-- A single raw coefficient funds a whole pure window. Only the first edge at
index seven needs a ternary exclusion for its smaller power of three. -/
theorem triplingPositive_pureWindowFromNineteen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v a z : ℕ} (hv : Odd v) (ha : 7 ≤ a) (haz : a ≤ z)
    (hguard : 8 ≤ a ∨ (v % 9 ≠ 2 ∧ v % 9 ≠ 4))
    (hprice : triplingPositiveNineteenWindowPrice z * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ a * v) ↔ P (3 ^ z * v) := by
  have hstep (i : ℕ) (hai : a ≤ i) (hiz : i < z) : P (3 ^ i * v) ↔ P (3 ^ (i + 1) * v) := by
    let m := i - 5
    let n := i - 4
    have hm : 2 ≤ m := by dsimp [m]; omega
    have hn : 3 ≤ n := by dsimp [n]; omega
    have hs : triplingPositiveNineteenBase m 1 v % 81 ≠ 1 ∧
        triplingPositiveNineteenBase m 1 v % 81 ≠ 64 := by
      by_cases h : 3 ≤ m
      · exact clock35NineteenLargeGuard h
      · have hm2 : m = 2 := by omega
        rw [hm2]
        have hres : v % 9 ≠ 2 ∧ v % 9 ≠ 4 := by
          rcases hguard with hl | hr
          · dsimp [m] at hm2
            omega
          · exact hr
        exact clock35NineteenSmallGuard (by decide : (1 : ℕ) ≤ 1) hres.2 (by simpa using hres.1)
    have hl := clock35NineteenLargeGuard (e := 0) (v := v) hn
    have hpow : (3 : ℕ) ^ n ≤ 3 ^ (z - 5) :=
      Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by dsimp [n]; omega)
    have hcoef : (2 : ℕ) ^ 15 * 3 ^ m ≤ 2 ^ 14 * 3 ^ (z - 5) := by
      calc
        2 ^ 15 * 3 ^ m ≤ 2 ^ 14 * (3 * 3 ^ m) := by
          rw [show (2 : ℕ) ^ 15 = 2 ^ 14 * 2 by decide, mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
        _ = 2 ^ 14 * 3 ^ n := by
          rw [show n = m + 1 by dsimp [m, n]; omega, pow_succ]
          ring
        _ ≤ 2 ^ 14 * 3 ^ (z - 5) := Nat.mul_le_mul_left _ hpow
    have hfirst := triplingPositive_nineteenBridge hp hm (by decide : (1 : ℕ) ≤ 1) hv
      (clock35NineteenPrice hW hv hs.1 hs.2
        ((Nat.mul_le_mul_right v (Nat.add_le_add_left hcoef 20)).trans hprice)) hbelow
    have hsecond := triplingPositive_nineteenBridge hp (by omega : 2 ≤ n) (by decide : (0 : ℕ) ≤ 1) hv
      (clock35NineteenPrice hW hv hl.1 hl.2
        ((Nat.mul_le_mul_right v (Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ 14) hpow) 20)).trans hprice))
      hbelow
    have hf : P (3 ^ i * v) ↔ P (2 + 3 ^ (i + 2) * v) := by
      simpa only [triplingMixedPhaseLabel, one_ne_zero, ite_false, ite_true,
        show (1 : ℕ) - 1 = 0 by decide, show m + 4 + 1 = i by dsimp [m]; omega,
        show m + 5 = i by dsimp [m]; omega] using hfirst.symm
    have hs' : P (2 + 3 ^ (i + 2) * v) ↔ P (3 ^ (i + 1) * v) := by
      simpa only [triplingMixedPhaseLabel, one_ne_zero, ite_false, ite_true,
        show (1 : ℕ) - 0 = 1 by decide, Nat.add_zero,
        show n + 4 = i by dsimp [n]; omega, show n + 5 = i + 1 by dsimp [n]; omega] using hsecond.symm
    exact hf.trans hs'
  have hpath (k : ℕ) (hk : a + k ≤ z) : P (3 ^ a * v) ↔ P (3 ^ (a + k) * v) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.add_succ]; exact (ih (by omega)).trans (hstep (a + k) (by omega) (by omega))
  simpa only [Nat.add_sub_of_le haz] using hpath (z - a) (by omega)

private def clock35EarlySecondNineFamily : TriplingAffineCofactorFamily :=
  ⟨162, 43, 2 ^ 29, 1, 0, 9, 0⟩

private theorem clock35EarlySecondNineChecked :
    (⟨0, 0, [
    ⟨49653, 8, 0, 4, false, 1, 8, true⟩,
    ⟨99225, 9, 0, 4, false, 2, 3, true⟩,
    ⟨49599, 8, 0, 3, false, 4, 3, true⟩,
    ⟨49581, 8, 0, 2, false, 6, 6, true⟩,
    ⟨99153, 9, 0, 2, false, 2, 3, true⟩],
      (9, 1)⟩ : TriplingAffineCofactorChart).checked clock35EarlySecondNineFamily = true := by decide

private theorem clock35EarlySecondNineComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 43) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (9 * v) := by
  simpa only [clock35EarlySecondNineFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock35EarlySecondNineChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock35EarlyThirdNineFamily : TriplingAffineCofactorFamily :=
  ⟨486, 79, 2 ^ 28, 1, 0, 9, 0⟩

private theorem clock35EarlyThirdNineChecked :
    (⟨0, 0, [
    ⟨971109, 13, 0, 4, false, 1, 13, true⟩,
    ⟨2134, 1, 2, 0, true, 12, 0, true⟩],
      (1, 1)⟩ : TriplingAffineCofactorChart).checked clock35EarlyThirdNineFamily = true := by decide

private theorem clock35EarlyThirdNineComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 79) (hprice : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (9 * v) := by
  simpa only [clock35EarlyThirdNineFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock35EarlyThirdNineChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock35EarlyFiveToSevenFamily : TriplingAffineCofactorFamily :=
  ⟨162, 25, 2 ^ 18, 3 ^ 5, 0, 3 ^ 7, 0⟩

private theorem clock35EarlyFiveToSevenChecked :
    (⟨0, 0, [
    ⟨7372890, 16, 0, 3, false, 1, 16, false⟩,
    ⟨14745654, 17, 0, 2, false, 12, 13, false⟩,
    ⟨3686419, 15, 0, 0, true, 10, 8, false⟩],
      (15, 1)⟩ : TriplingAffineCofactorChart).checked clock35EarlyFiveToSevenFamily = true := by decide

private theorem clock35EarlyFiveToSevenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 25) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 5 * v) ↔ P (3 ^ 7 * v) := by
  simpa only [clock35EarlyFiveToSevenFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock35EarlyFiveToSevenChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock35EarlyThirdLowerFamily : TriplingAffineCofactorFamily :=
  ⟨486, 79, 2 ^ 12, 9, 0, 3 ^ 5, 0⟩

private theorem clock35EarlyThirdLowerChecked :
    (⟨0, 0, [
    ⟨60678, 9, 0, 2, false, 1, 9, false⟩,
    ⟨121347, 10, 0, 2, false, 3, 4, false⟩,
    ⟨485382, 12, 0, 1, false, 0, 2, false⟩],
      (12, 1)⟩ : TriplingAffineCofactorChart).checked clock35EarlyThirdLowerFamily = true := by decide

private theorem clock35EarlyThirdLowerComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 79) (hprice : 2 ^ 12 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (9 * v) ↔ P (3 ^ 5 * v) := by
  simpa only [clock35EarlyThirdLowerFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock35EarlyThirdLowerChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock35EarlyThirdUpperEvenFamily : TriplingAffineCofactorFamily :=
  ⟨972, 295, 2 ^ 30, 1, 0, 3 ^ 5, 0⟩

private theorem clock35EarlyThirdUpperEvenChecked :
    (⟨0, 0, [
    ⟨906237, 12, 0, 2, false, 0, 10, true⟩,
    ⟨14499738, 16, 0, 2, false, 2, 6, false⟩,
    ⟨906228, 12, 0, 4, true, 16, 12, true⟩,
    ⟨56646, 8, 0, 3, false, 4, 0, false⟩,
    ⟨226566, 10, 0, 2, false, 0, 2, true⟩,
    ⟨7249932, 15, 0, 3, false, 3, 8, true⟩],
      (14, 1)⟩ : TriplingAffineCofactorChart).checked clock35EarlyThirdUpperEvenFamily = true := by decide

private theorem clock35EarlyThirdUpperEvenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 295) (hprice : 2 ^ 30 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 5 * v) := by
  simpa only [clock35EarlyThirdUpperEvenFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock35EarlyThirdUpperEvenChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock35EarlyThirdUpperOddFamily : TriplingAffineCofactorFamily :=
  ⟨972, 781, 2 ^ 30, 1, 0, 3 ^ 5, 0⟩

private theorem clock35EarlyThirdUpperOddChecked :
    (⟨0, 0, [
    ⟨2399229, 12, 0, 2, false, 0, 10, true⟩,
    ⟨4798449, 13, 0, 2, false, 2, 3, true⟩,
    ⟨2399220, 12, 0, 4, true, 13, 12, true⟩,
    ⟨149958, 8, 0, 3, false, 4, 0, false⟩,
    ⟨599814, 10, 0, 2, false, 0, 2, true⟩,
    ⟨19193868, 15, 0, 3, false, 3, 8, true⟩],
      (14, 1)⟩ : TriplingAffineCofactorChart).checked clock35EarlyThirdUpperOddFamily = true := by decide

private theorem clock35EarlyThirdUpperOddComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 781) (hprice : 2 ^ 30 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 5 * v) := by
  simpa only [clock35EarlyThirdUpperOddFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock35EarlyThirdUpperOddChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock35EarlyFourthFamily : TriplingAffineCofactorFamily :=
  ⟨162, 25, 2 ^ 28, 1, 0, 3 ^ 5, 0⟩

private theorem clock35EarlyFourthChecked :
    (⟨0, 0, [
    ⟨460809, 12, 0, 4, true, 0, 11, true⟩,
    ⟨115209, 10, 0, 3, false, 2, 0, true⟩,
    ⟨460818, 12, 0, 2, false, 0, 2, false⟩],
      (12, 1)⟩ : TriplingAffineCofactorChart).checked clock35EarlyFourthFamily = true := by decide

private theorem clock35EarlyFourthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 25) (hprice : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 5 * v) := by
  simpa only [clock35EarlyFourthFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock35EarlyFourthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock35EarlySeventhFamily : TriplingAffineCofactorFamily :=
  ⟨4374, 997, 2 ^ 24, 1, 0, 3 ^ 8, 0⟩

private theorem clock35EarlySeventhChecked :
    (⟨0, 0, [
    ⟨10889886, 16, 0, 1, false, 0, 15, false⟩,
    ⟨696953406, 22, 0, 1, true, 15, 21, false⟩,
    ⟨44605024896, 28, 0, 1, true, 20, 26, false⟩],
      (28, 1)⟩ : TriplingAffineCofactorChart).checked clock35EarlySeventhFamily = true := by decide

private theorem clock35EarlySeventhComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 997) (hprice : 2 ^ 24 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 8 * v) := by
  simpa only [clock35EarlySeventhFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock35EarlySeventhChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock35EarlyEightToNineFamily : TriplingAffineCofactorFamily :=
  ⟨54, 25, 2 ^ 21, 3 ^ 8, 0, 3 ^ 9, 0⟩

private theorem clock35EarlyEightToNineChecked :
    (⟨0, 0, [
    ⟨353894598, 20, 0, 2, false, 1, 20, false⟩],
      (20, 1)⟩ : TriplingAffineCofactorChart).checked clock35EarlyEightToNineFamily = true := by decide

private theorem clock35EarlyEightToNineComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 25) (hprice : 2 ^ 21 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 8 * v) ↔ P (3 ^ 9 * v) := by
  simpa only [clock35EarlyEightToNineFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock35EarlyEightToNineChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock35EarlyToSevenFamily : TriplingAffineCofactorFamily :=
  ⟨4374, 997, 2 ^ 17, 3 ^ 8, 0, 3 ^ 7, 0⟩

private theorem clock35EarlyToSevenChecked :
    (⟨0, 0, [
    ⟨87119191, 19, 0, 0, true, 1, 19, false⟩],
      (19, 1)⟩ : TriplingAffineCofactorChart).checked clock35EarlyToSevenFamily = true := by decide

private theorem clock35EarlyToSevenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 997) (hprice : 2 ^ 17 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 8 * v) ↔ P (3 ^ 7 * v) := by
  simpa only [clock35EarlyToSevenFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock35EarlyToSevenChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock35EarlyMiddle25Family : TriplingAffineCofactorFamily :=
  ⟨54, 25, 2 ^ 18, 3 ^ 6, 2, 3 ^ 7, 0⟩

private theorem clock35EarlyMiddle25Checked :
    (⟨0, 0, [
    ⟨1382436, 12, 0, 2, false, 0, 11, false⟩,
    ⟨5529636, 14, 0, 2, false, 9, 11, false⟩,
    ⟨11059257, 15, 0, 1, true, 9, 10, false⟩],
      (15, 1)⟩ : TriplingAffineCofactorChart).checked clock35EarlyMiddle25Family = true := by decide

private theorem clock35EarlyMiddle25Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 25) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 6 * v) ↔ P (3 ^ 7 * v) := by
  simpa only [clock35EarlyMiddle25Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock35EarlyMiddle25Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock35EarlyMiddle43Family : TriplingAffineCofactorFamily :=
  ⟨54, 43, 2 ^ 18, 3 ^ 6, 2, 3 ^ 7, 0⟩

private theorem clock35EarlyMiddle43Checked :
    (⟨0, 0, [
    ⟨2377764, 12, 0, 2, false, 0, 11, false⟩,
    ⟨9510948, 14, 0, 2, false, 9, 11, false⟩,
    ⟨19021881, 15, 0, 1, true, 9, 10, false⟩],
      (15, 1)⟩ : TriplingAffineCofactorChart).checked clock35EarlyMiddle43Family = true := by decide

private theorem clock35EarlyMiddle43Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 43) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 6 * v) ↔ P (3 ^ 7 * v) := by
  simpa only [clock35EarlyMiddle43Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock35EarlyMiddle43Checked hr
      (Nat.mod_one _).symm hprice hbelow

def triplingClockThirtyFiveEarlyShallowExponent (D : ℕ) : ℕ :=
  if D = 2 then 16 else if D = 3 then 15 else if D ≤ 5 then 13 else
    if D = 6 then 12 else if D ≤ 8 then 10 else if D = 9 then 9 else 8

def triplingClockThirtyFiveEarlyShallowPrice (D : ℕ) : ℕ :=
  if D ≤ 3 then 2 ^ 30 else if D ≤ 6 then 2 ^ 28 else 2 ^ 24

private theorem clock35EarlyLowResidue {d D u v r : ℕ}
    (hshape : 3 ^ D * u = 1 + 2 ^ 35 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hr : r < 2 * 3 ^ (D + 2)) (hrodd : Odd r)
    (hcop : Nat.Coprime (3 ^ (D + 2)) (2 ^ (d + 35))) (hcop₂ : Nat.Coprime 2 (3 ^ (D + 2)))
    (htest : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 35) * r) (3 ^ D)) :
    v % (2 * 3 ^ (D + 2)) = r := by
  let k := (2 ^ d * u) / 9
  have hu : 2 ^ d * u = 1 + 9 * k := by
    dsimp [k]
    rw [← hadm]
    exact (Nat.mod_add_div _ _).symm
  have hprod : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 35) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  have hm : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 35) * v) (3 ^ D) := by
    change (2 ^ d + 2 ^ (d + 35) * v) % (3 ^ (D + 2)) = 3 ^ D % (3 ^ (D + 2))
    rw [← hprod, hu, show 3 ^ D * (1 + 9 * k) = 3 ^ D + 3 ^ (D + 2) * k by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left]
  have hternary := (Nat.ModEq.add_left_cancel' (2 ^ d) (hm.trans htest.symm)).cancel_left_of_coprime hcop
  have hparity : Nat.ModEq 2 v r := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hrodd).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop₂).mp ⟨hparity, hternary⟩
  change v % (2 * 3 ^ (D + 2)) = r % (2 * 3 ^ (D + 2)) at hboth
  rwa [Nat.mod_eq_of_lt hr] at hboth

private theorem clock35EarlyThirdUpperSplit {v : ℕ} (hr : v % 486 = 295) :
    v % 972 = 295 ∨ v % 972 = 781 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 972)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 972)
  omega

private theorem clock35EarlyBudgetCheck : ∀ D : Fin 11, 2 ≤ D.val →
    3 ^ D.val * triplingClockThirtyFiveEarlyShallowPrice D.val ≤ 2 ^ (D.val - 3 + 35) := by decide

theorem triplingClockThirtyFiveEarlyShallowBudget {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 35 * v) :
    triplingClockThirtyFiveEarlyShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock35EarlyBudgetCheck ⟨D, by omega⟩ hlo
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D - 3 + 35 ≤ d + 35))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 35) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock35SmallWindowRaw {P : ℕ → Prop} {W : ℕ → ℕ}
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

private theorem clock35SecondPath {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 162 = 43) (hu : v % 9 = 7) (hprice : 2 ^ 30 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (3 ^ 15 * v) := by
  have h54 : v % 54 = 43 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 54 ∣ 162), hr]
  have h9 := clock35EarlySecondNineComparison hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 29 ≤ 2 ^ 30)).trans hprice) hbelow
  have h4 : P (9 * v) ↔ P (2 + 3 ^ 6 * v) :=
    clock35SmallWindowRaw hp hW (a := 4) (z := 9) hv (by decide) (by decide)
      ((Nat.mul_le_mul_right v
        (by decide : 1048576 * triplingPositiveSmallPhaseBase 1 (9 - 1) + 1 ≤ 2 ^ 30)).trans hprice)
      hbelow
  have h7 := clock35EarlyMiddle43Comparison hp hW h54
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 18 ≤ 2 ^ 30)).trans hprice) hbelow
  have hguard : 8 ≤ 7 ∨ (v % 9 ≠ 2 ∧ v % 9 ≠ 4) := by rw [hu]; decide
  have h15 := triplingPositive_pureWindowFromNineteen hp hW (a := 7) (z := 15) hv
    (by decide) (by decide) hguard
    ((Nat.mul_le_mul_right v (by decide : triplingPositiveNineteenWindowPrice 15 ≤ 2 ^ 30)).trans hprice)
    hbelow
  exact h9.trans (h4.trans (h7.trans h15))

private theorem clock35ThirdContinuation {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 54 = 25) (hu : v % 9 = 7) (hprice : 2 ^ 30 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 5 * v) ↔ P (3 ^ 14 * v) := by
  have h4 : P (2 + 3 ^ 6 * v) ↔ P (3 ^ 5 * v) :=
    clock35SmallWindowRaw hp hW (a := 9) (z := 10) hv (by decide) (by decide)
      ((Nat.mul_le_mul_right v
        (by decide : 1048576 * triplingPositiveSmallPhaseBase 1 (10 - 1) + 1 ≤ 2 ^ 30)).trans hprice)
      hbelow
  have h7 := clock35EarlyMiddle25Comparison hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 18 ≤ 2 ^ 30)).trans hprice) hbelow
  have hguard : 8 ≤ 7 ∨ (v % 9 ≠ 2 ∧ v % 9 ≠ 4) := by rw [hu]; decide
  have h14 := triplingPositive_pureWindowFromNineteen hp hW (a := 7) (z := 14) hv
    (by decide) (by decide) hguard
    ((Nat.mul_le_mul_right v (by decide : triplingPositiveNineteenWindowPrice 14 ≤ 2 ^ 30)).trans hprice)
    hbelow
  exact h4.symm.trans (h7.trans h14)

private theorem clock35EarlyPure {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 35 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockThirtyFiveEarlyShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (3 ^ (triplingClockThirtyFiveEarlyShallowExponent D - 1) * v) := by
  have h18 : v % 18 = 7 :=
    triplingUpperCofactorResidue (m := 2) (r := 7) hlo (by decide) hshape hv (by decide)
  have h9 : v % 9 = 7 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 18), h18]
  by_cases h2 : D = 2
  · subst D
    have hd : d = 0 := by omega
    subst d
    have hr : v % 162 = 43 := clock35EarlyLowResidue (r := 43) hshape hadm hv
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact clock35SecondPath hp hW hv hr h9 hprice hbelow
  have hr54 : v % 54 = 25 :=
    triplingUpperCofactorResidue (m := 3) (r := 25) (by omega) (by decide) hshape hv (by decide)
  by_cases h3 : D = 3
  · subst D
    have hraw : 2 ^ 30 * v ≤ b := hprice
    have hprefix : P v ↔ P (3 ^ 5 * v) := by
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      · have hr : v % 486 = 79 := clock35EarlyLowResidue (r := 79) hshape hadm hv
          (by decide) (by decide) (by decide) (by decide) (by decide)
        have hfirst := clock35EarlyThirdNineComparison hp hW hr
          ((Nat.mul_le_mul_right v (by decide : 2 ^ 28 ≤ 2 ^ 30)).trans hraw) hbelow
        exact hfirst.trans (clock35EarlyThirdLowerComparison hp hW hr
          ((Nat.mul_le_mul_right v (by decide : 2 ^ 12 ≤ 2 ^ 30)).trans hraw) hbelow)
      · have hr : v % 486 = 295 := clock35EarlyLowResidue (r := 295) hshape hadm hv
          (by decide) (by decide) (by decide) (by decide) (by decide)
        rcases clock35EarlyThirdUpperSplit hr with he | he
        · exact clock35EarlyThirdUpperEvenComparison hp hW he hraw hbelow
        · exact clock35EarlyThirdUpperOddComparison hp hW he hraw hbelow
    exact hprefix.trans (clock35ThirdContinuation hp hW hv hr54 h9 hraw hbelow)
  have hgt : ¬ D ≤ 3 := by omega
  by_cases h6 : D ≤ 6
  · have hr : v % 162 = 25 :=
      triplingUpperCofactorResidue (m := 4) (r := 25) (by omega) (by decide) hshape hv (by decide)
    have hraw : 2 ^ 28 * v ≤ b := by
      simpa only [triplingClockThirtyFiveEarlyShallowPrice, ite_eq_right hgt, ite_eq_left h6] using hprice
    have h5 := clock35EarlyFourthComparison hp hW hr hraw hbelow
    have h7 := h5.trans (clock35EarlyFiveToSevenComparison hp hW hr
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 18 ≤ 2 ^ 28)).trans hraw) hbelow)
    have hguard : 8 ≤ 7 ∨ (v % 9 ≠ 2 ∧ v % 9 ≠ 4) := by rw [h9]; decide
    have h11 := triplingPositive_pureWindowFromNineteen hp hW (a := 7) (z := 11) hv
      (by decide) (by decide) hguard
      ((Nat.mul_le_mul_right v (by decide : triplingPositiveNineteenWindowPrice 11 ≤ 2 ^ 28)).trans hraw)
      hbelow
    have h12 := triplingPositive_pureWindowFromNineteen hp hW (a := 7) (z := 12) hv
      (by decide) (by decide) hguard
      ((Nat.mul_le_mul_right v (by decide : triplingPositiveNineteenWindowPrice 12 ≤ 2 ^ 28)).trans hraw)
      hbelow
    rcases (show D = 4 ∨ D = 5 ∨ D = 6 by omega) with rfl | rfl | rfl
    · exact h7.trans h12
    · exact h7.trans h12
    · exact h7.trans h11
  have hr : v % 4374 = 997 :=
    triplingUpperCofactorResidue (m := 7) (r := 997) (by omega) (by decide) hshape hv (by decide)
  have hraw : 2 ^ 24 * v ≤ b := by
    simpa only [triplingClockThirtyFiveEarlyShallowPrice, ite_eq_right hgt, ite_eq_right h6] using hprice
  have h8 := clock35EarlySeventhComparison hp hW hr hraw hbelow
  have h9 := h8.trans (clock35EarlyEightToNineComparison hp hW hr54
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 21 ≤ 2 ^ 24)).trans hraw) hbelow)
  rcases (show D = 7 ∨ D = 8 ∨ D = 9 ∨ D = 10 by omega) with rfl | rfl | rfl | rfl
  · exact h9
  · exact h9
  · exact h8
  · exact h8.trans (clock35EarlyToSevenComparison hp hW hr
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 17 ≤ 2 ^ 24)).trans hraw) hbelow)

theorem triplingClockThirtyFiveEarlyShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 35 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockThirtyFiveEarlyShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (1 + 3 ^ triplingClockThirtyFiveEarlyShallowExponent D * v) := by
  let E := triplingClockThirtyFiveEarlyShallowExponent D
  have he : 1 ≤ E := by
    dsimp [E, triplingClockThirtyFiveEarlyShallowExponent]
    split_ifs <;> decide
  have h := triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)
  have hterminal : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
    simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using h
  exact (clock35EarlyPure hp hW hlo hhi hphase hshape hv hadm hprice hbelow).trans hterminal.symm

private theorem clock35EarlyReference : ∀ D : Fin 11, 2 ≤ D.val →
    TriplingScaledClockReplay D.val 35 0 (triplingClockThirtyFiveEarlyShallowExponent D.val) 1 1 := by decide

theorem triplingClockThirtyFiveEarlyShallowLanding {D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hshape : 3 ^ D * u = 1 + 2 ^ 35 * v) :
    shortcutStep^[35] u = 1 + 3 ^ triplingClockThirtyFiveEarlyShallowExponent D * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (35 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hland, hodds⟩ := clock35EarlyReference ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (Nat.zero_le D) hx hland hodds

private theorem clock35EarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem triplingAgreement_of_clockThirtyFiveEarlyShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 35 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hshape
    omega
  have hleft := (clock35EarlyLabel hp (shortcutFork_halvings d u)).trans
    (clock35EarlyLabel hp (triplingClockThirtyFiveEarlyShallowLanding hlo hhi hshape))
  have hcmp := triplingClockThirtyFiveEarlyShallowComparison hp hW hlo hhi hphase hshape hv hadm
    (triplingClockThirtyFiveEarlyShallowBudget hlo hhi hphase hshape) hbelow
  exact hleft.trans (hcmp.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 35) hphase hshape).symm)

#print axioms triplingPositive_nineteenBridge
#print axioms triplingPositive_pureWindowFromNineteen
#print axioms triplingClockThirtyFiveEarlyShallowBudget
#print axioms triplingClockThirtyFiveEarlyShallowComparison
#print axioms triplingClockThirtyFiveEarlyShallowLanding
#print axioms triplingAgreement_of_clockThirtyFiveEarlyShallow

end CollatzConjecture
