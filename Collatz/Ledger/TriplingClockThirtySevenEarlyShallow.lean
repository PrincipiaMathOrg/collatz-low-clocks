import Collatz.Ledger.TriplingClockThirtyNineEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 700

private def clock37EarlySecondFamily : TriplingAffineCofactorFamily :=
  ⟨162, 31, 2 ^ 31, 9, 0, 3 ^ 16, 0⟩

private theorem clock37EarlySecondChecked :
    (⟨0, 0, [
    ⟨1117, 3, 0, 0, false, 1, 3, true⟩,
    ⟨2233, 4, 0, 0, false, 2, 3, true⟩,
    ⟨1142856, 13, 0, 3, false, 2, 11, false⟩,
    ⟨571404, 12, 0, 1, false, 10, 9, false⟩,
    ⟨2285580, 14, 0, 1, false, 9, 11, false⟩,
    ⟨146276550, 20, 0, 3, false, 9, 15, false⟩,
    ⟨1170210996, 23, 0, 3, false, 18, 21, false⟩,
    ⟨585105418, 22, 0, 0, false, 21, 20, false⟩,
    ⟨5265948682, 22, 2, 0, false, 20, 20, false⟩,
    ⟨47393538058, 22, 4, 0, false, 20, 20, false⟩],
      (22, 1)⟩ : TriplingAffineCofactorChart).checked clock37EarlySecondFamily = true := by decide

private theorem clock37EarlySecondComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 31) (hprice : 2 ^ 31 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (9 * v) ↔ P (3 ^ 16 * v) := by
  simpa only [clock37EarlySecondFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock37EarlySecondChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock37EarlyThirdLowerEntryFamily : TriplingAffineCofactorFamily :=
  ⟨486, 445, 2 ^ 30, 1, 0, 3 ^ 3, 2⟩

private theorem clock37EarlyThirdLowerEntryChecked :
    (⟨0, 0, [
    ⟨21878100, 15, 0, 4, false, 1, 15, true⟩,
    ⟨683586, 10, 0, 3, false, 13, 8, false⟩],
      (9, 0)⟩ : TriplingAffineCofactorChart).checked clock37EarlyThirdLowerEntryFamily = true := by decide

private theorem clock37EarlyThirdLowerEntryComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 445) (hprice : 2 ^ 30 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 3 * v) := by
  simpa only [clock37EarlyThirdLowerEntryFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock37EarlyThirdLowerEntryChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock37EarlyThirdLowerFamily : TriplingAffineCofactorFamily :=
  ⟨486, 445, 2 ^ 27, 3 ^ 3, 2, 3 ^ 6, 0⟩

private theorem clock37EarlyThirdLowerChecked :
    (⟨0, 0, [
    ⟨1367145, 11, 0, 3, false, 0, 10, true⟩,
    ⟨16021, 3, 1, 0, false, 9, 1, true⟩,
    ⟨341769, 9, 0, 1, false, 2, 8, false⟩,
    ⟨21872700, 15, 0, 3, false, 7, 13, false⟩,
    ⟨10936326, 14, 0, 1, false, 13, 12, false⟩],
      (14, 1)⟩ : TriplingAffineCofactorChart).checked clock37EarlyThirdLowerFamily = true := by decide

private theorem clock37EarlyThirdLowerComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 445) (hprice : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 3 * v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock37EarlyThirdLowerFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock37EarlyThirdLowerChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock37EarlyThirdUpperOddFamily : TriplingAffineCofactorFamily :=
  ⟨972, 13, 2 ^ 32, 1, 0, 3 ^ 6, 0⟩

private theorem clock37EarlyThirdUpperOddChecked :
    (⟨0, 0, [
    ⟨159741, 14, 0, 2, false, 0, 12, true⟩,
    ⟨319473, 15, 0, 2, false, 2, 3, true⟩,
    ⟨159732, 14, 0, 4, true, 15, 14, true⟩,
    ⟨9990, 10, 0, 3, false, 4, 0, false⟩,
    ⟨39942, 12, 0, 2, false, 0, 2, true⟩,
    ⟨1277964, 17, 0, 3, false, 3, 8, true⟩],
      (16, 1)⟩ : TriplingAffineCofactorChart).checked clock37EarlyThirdUpperOddFamily = true := by decide

private theorem clock37EarlyThirdUpperOddComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 13) (hprice : 2 ^ 32 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock37EarlyThirdUpperOddFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock37EarlyThirdUpperOddChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock37EarlyThirdUpperEvenFamily : TriplingAffineCofactorFamily :=
  ⟨972, 499, 2 ^ 32, 1, 0, 3 ^ 6, 0⟩

private theorem clock37EarlyThirdUpperEvenChecked :
    (⟨0, 0, [
    ⟨6131709, 14, 0, 2, false, 0, 12, true⟩,
    ⟨98107290, 18, 0, 2, false, 2, 6, false⟩,
    ⟨6131700, 14, 0, 4, true, 18, 14, true⟩,
    ⟨383238, 10, 0, 3, false, 4, 0, false⟩,
    ⟨1532934, 12, 0, 2, false, 0, 2, true⟩,
    ⟨49053708, 17, 0, 3, false, 3, 8, true⟩],
      (16, 1)⟩ : TriplingAffineCofactorChart).checked clock37EarlyThirdUpperEvenFamily = true := by decide

private theorem clock37EarlyThirdUpperEvenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 499) (hprice : 2 ^ 32 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock37EarlyThirdUpperEvenFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock37EarlyThirdUpperEvenChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock37EarlyFourthFamily : TriplingAffineCofactorFamily :=
  ⟨162, 67, 2 ^ 30, 1, 0, 3 ^ 6, 0⟩

private theorem clock37EarlyFourthChecked :
    (⟨0, 0, [
    ⟨4939785, 14, 0, 4, true, 0, 13, true⟩,
    ⟨1234953, 12, 0, 3, false, 2, 0, true⟩,
    ⟨4939794, 14, 0, 2, false, 0, 2, false⟩],
      (14, 1)⟩ : TriplingAffineCofactorChart).checked clock37EarlyFourthFamily = true := by decide

private theorem clock37EarlyFourthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 67) (hprice : 2 ^ 30 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock37EarlyFourthFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock37EarlyFourthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock37EarlySixthFamily : TriplingAffineCofactorFamily :=
  ⟨1458, 67, 2 ^ 24, 1, 0, 3 ^ 9, 0⟩

private theorem clock37EarlySixthChecked :
    (⟨0, 0, [
    ⟨68608, 11, 0, 0, false, 0, 10, false⟩,
    ⟨4390905, 17, 0, 1, true, 0, 6, false⟩,
    ⟨8992587690, 28, 0, 2, true, 16, 27, false⟩,
    ⟨562036734, 24, 0, 2, true, 7, 3, false⟩],
      (24, 1)⟩ : TriplingAffineCofactorChart).checked clock37EarlySixthFamily = true := by decide

private theorem clock37EarlySixthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 67) (hprice : 2 ^ 24 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 9 * v) := by
  simpa only [clock37EarlySixthFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock37EarlySixthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock37EarlySeventhFamily : TriplingAffineCofactorFamily :=
  ⟨4374, 2983, 2 ^ 26, 1, 0, 3 ^ 9, 0⟩

private theorem clock37EarlySeventhChecked :
    (⟨0, 0, [
    ⟨130329246, 18, 0, 1, false, 0, 17, false⟩,
    ⟨8341072446, 24, 0, 1, true, 15, 21, false⟩,
    ⟨533828643456, 30, 0, 1, true, 20, 26, false⟩],
      (30, 1)⟩ : TriplingAffineCofactorChart).checked clock37EarlySeventhFamily = true := by decide

private theorem clock37EarlySeventhComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 2983) (hprice : 2 ^ 26 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 9 * v) := by
  simpa only [clock37EarlySeventhFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock37EarlySeventhChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock37EarlyToTwelveFamily : TriplingAffineCofactorFamily :=
  ⟨1458, 67, 2 ^ 24, 3 ^ 10, 0, 3 ^ 12, 0⟩

private theorem clock37EarlyToTwelveChecked :
    (⟨0, 0, [
    ⟨4496293890, 27, 0, 2, false, 1, 27, false⟩],
      (27, 1)⟩ : TriplingAffineCofactorChart).checked clock37EarlyToTwelveFamily = true := by decide

private theorem clock37EarlyToTwelveComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 67) (hprice : 2 ^ 24 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 10 * v) ↔ P (3 ^ 12 * v) := by
  simpa only [clock37EarlyToTwelveFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock37EarlyToTwelveChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock37EarlyToEightFamily : TriplingAffineCofactorFamily :=
  ⟨4374, 2983, 2 ^ 26, 3 ^ 9, 0, 3 ^ 8, 0⟩

private theorem clock37EarlyToEightChecked :
    (⟨0, 0, [
    ⟨1042634071, 21, 0, 0, true, 1, 21, false⟩],
      (21, 1)⟩ : TriplingAffineCofactorChart).checked clock37EarlyToEightFamily = true := by decide

private theorem clock37EarlyToEightComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 2983) (hprice : 2 ^ 26 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 9 * v) ↔ P (3 ^ 8 * v) := by
  simpa only [clock37EarlyToEightFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock37EarlyToEightChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock37EarlySixToEightFamily : TriplingAffineCofactorFamily :=
  ⟨54, 13, 2 ^ 22, 3 ^ 6, 0, 3 ^ 8, 0⟩

private theorem clock37EarlySixToEightChecked :
    (⟨0, 0, [
    ⟨736106076, 22, 0, 3, false, 1, 22, false⟩,
    ⟨5750803, 15, 0, 0, true, 21, 14, false⟩],
      (15, 1)⟩ : TriplingAffineCofactorChart).checked clock37EarlySixToEightFamily = true := by decide

private theorem clock37EarlySixToEightComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 13) (hprice : 2 ^ 22 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 6 * v) ↔ P (3 ^ 8 * v) := by
  simpa only [clock37EarlySixToEightFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock37EarlySixToEightChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock37EarlyElevenToThirteenFamily : TriplingAffineCofactorFamily :=
  ⟨54, 13, 2 ^ 26, 3 ^ 11, 0, 3 ^ 13, 0⟩

private theorem clock37EarlyElevenToThirteenChecked :
    (⟨0, 0, [
    ⟨736100362, 22, 0, 0, false, 1, 22, false⟩],
      (22, 1)⟩ : TriplingAffineCofactorChart).checked clock37EarlyElevenToThirteenFamily = true := by decide

private theorem clock37EarlyElevenToThirteenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 13) (hprice : 2 ^ 26 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 11 * v) ↔ P (3 ^ 13 * v) := by
  simpa only [clock37EarlyElevenToThirteenFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock37EarlyElevenToThirteenChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock37EarlyToFifteenFamily : TriplingAffineCofactorFamily :=
  ⟨54, 13, 2 ^ 29, 3 ^ 13, 0, 3 ^ 15, 0⟩

private theorem clock37EarlyToFifteenChecked :
    (⟨0, 0, [
    ⟨6624903178, 22, 2, 0, false, 1, 22, false⟩],
      (22, 1)⟩ : TriplingAffineCofactorChart).checked clock37EarlyToFifteenFamily = true := by decide

private theorem clock37EarlyToFifteenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 13) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 13 * v) ↔ P (3 ^ 15 * v) := by
  simpa only [clock37EarlyToFifteenFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock37EarlyToFifteenChecked hr
      (Nat.mod_one _).symm hprice hbelow

def triplingPositivePhasedTwentyTwoBase (i e v : ℕ) : ℕ :=
  22 + 2 ^ (2 * i + 3 + e) * (3 * v)

/-- One admissible, funded comparison advances either parity of the positive phase. -/
theorem triplingPositive_nextPhaseFromTwentyTwo {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b i e v : ℕ} (hi : 8 ≤ i) (he : e ≤ 1) (hv : Odd v)
    (hmod : triplingPositivePhasedTwentyTwoBase i e v % 9 = 1)
    (hprice : W (triplingPositivePhasedTwentyTwoBase i e v) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel v i e) ↔ P (triplingMixedPhaseLabel v (i + 1) e) := by
  exact triplingPositive_mixedAnchorBridge hp (A := 22) (H := 2 * i + 3 + e) (m := 1)
    (l := 11) (r := 19) (ol := 4) (or := 7) (kl := i - 4) (kr := i - 8)
    (il := i) (ir := i + 1) (el := e) (er := e) (by decide) hv he he
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by simpa only [triplingPositivePhasedTwentyTwoBase, pow_one] using hmod)
    (by simpa only [triplingPositivePhasedTwentyTwoBase, pow_one] using hprice) hbelow

private theorem clock37EarlyPureStep {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b i v : ℕ} (hi : 8 ≤ i) (hmax : i ≤ 10) (hv : Odd v) (hr : v % 54 = 13)
    (hbudget : (23 + 2 ^ (2 * i + 3) * 3) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ i * v) ↔ P (3 ^ (i + 1) * v) := by
  let c := triplingPositivePhasedTwentyTwoBase i 0 v
  have h27 : Nat.ModEq 27 v 13 := by
    change v % 27 = 13
    rw [← Nat.mod_mod_of_dvd v (by decide : 27 ∣ 54), hr]
  have h81 : c % 81 = triplingPositivePhasedTwentyTwoBase i 0 13 % 81 := by
    change Nat.ModEq (3 * 27) (22 + 2 ^ (2 * i + 3) * (3 * v))
      (22 + 2 ^ (2 * i + 3) * (3 * 13))
    exact ((h27.mul_left' 3).mul_left (2 ^ (2 * i + 3))).add_left 22
  have hmod : c % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 81), h81]
    interval_cases i <;> decide
  have h16 : c % 16 = 6 := by
    obtain ⟨k, hk⟩ := (show 16 ∣ (2 : ℕ) ^ (2 * i + 3) from Nat.pow_dvd_pow 2 (by omega : 4 ≤ 2 * i + 3))
    dsimp only [c, triplingPositivePhasedTwentyTwoBase, Nat.add_zero]
    rw [hk, mul_assoc]
    omega
  have hev : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have avoid (r : ℕ) (hr : triplingPositivePhasedTwentyTwoBase i 0 13 % 81 ≠ r % 81) : c % 243 ≠ r := by
    intro he
    apply hr
    rw [← h81, ← Nat.mod_mod_of_dvd c (by decide : 81 ∣ 243), he]
  have h1 : c % 243 ≠ 1 := avoid 1 (by interval_cases i <;> decide)
  have h17 : c % 243 ≠ 226 := avoid 226 (by interval_cases i <;> decide)
  have hrank := triplingEvenHelper_weight_of_residues hW hev (by omega) (by omega) h1 h17
  have hsize : c ≤ (22 + 2 ^ (2 * i + 3) * 3) * v := by
    dsimp only [c, triplingPositivePhasedTwentyTwoBase, Nat.add_zero]
    rw [add_mul, mul_assoc]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  have hcost := hsize.trans_lt ((Nat.mul_lt_mul_of_pos_right (by omega :
    22 + 2 ^ (2 * i + 3) * 3 < 23 + 2 ^ (2 * i + 3) * 3) hv.pos).trans_le hbudget)
  simpa only [triplingMixedPhaseLabel, ite_true] using triplingPositive_nextPhaseFromTwentyTwo
    hp hi (e := 0) (by decide) hv hmod
    (hrank.le.trans_lt (hcost.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))) hbelow

private theorem clock37EarlyFromSix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 54 = 13) (hbudget : 2 ^ 26 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ 6 * v) ↔ P (3 ^ 13 * v) := by
  have hstart := clock37EarlySixToEightComparison hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 22 ≤ 2 ^ 26)).trans hbudget) hbelow
  have hstep (i : ℕ) (hi : 8 ≤ i) (hmax : i ≤ 10) :
      P (3 ^ i * v) ↔ P (3 ^ (i + 1) * v) := by
    have hc : 23 + 2 ^ (2 * i + 3) * 3 ≤ 2 ^ 26 := by interval_cases i <;> decide
    exact clock37EarlyPureStep hp hW hi hmax hv hr ((Nat.mul_le_mul_right v hc).trans hbudget) hbelow
  have hstop := clock37EarlyElevenToThirteenComparison hp hW hr hbudget hbelow
  exact hstart.trans ((hstep 8 (by decide) (by decide)).trans ((hstep 9 (by decide) (by decide)).trans
    ((hstep 10 (by decide) (by decide)).trans hstop)))

private theorem clock37EarlyNineToTen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 54 = 13) (hprice : 2 ^ 24 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ 9 * v) ↔ P (3 ^ 10 * v) :=
  clock37EarlyPureStep hp hW (i := 9) (by decide) (by decide) hv hr
    ((Nat.mul_le_mul_right v (by decide : 23 + 2 ^ (2 * 9 + 3) * 3 ≤ 2 ^ 24)).trans hprice) hbelow

def triplingClockThirtySevenEarlyShallowExponent (D : ℕ) : ℕ :=
  if D = 2 then 17 else if D = 3 then 16 else if D ≤ 5 then 14 else
    if D = 6 then 13 else if D ≤ 8 then 11 else if D = 9 then 10 else 9

def triplingClockThirtySevenEarlyShallowPrice (D : ℕ) : ℕ :=
  if D = 2 then 2 ^ 33 else if D = 3 then 2 ^ 32 else if D ≤ 5 then 2 ^ 30 else
    if D = 6 then 2 ^ 24 else 2 ^ 26

private theorem clock37EarlyLowResidue {d D u v r : ℕ}
    (hshape : 3 ^ D * u = 1 + 2 ^ 37 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hr : r < 2 * 3 ^ (D + 2)) (hrodd : Odd r)
    (hcop : Nat.Coprime (3 ^ (D + 2)) (2 ^ (d + 37))) (hcop₂ : Nat.Coprime 2 (3 ^ (D + 2)))
    (htest : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 37) * r) (3 ^ D)) :
    v % (2 * 3 ^ (D + 2)) = r := by
  let k := (2 ^ d * u) / 9
  have hu : 2 ^ d * u = 1 + 9 * k := by
    dsimp [k]
    rw [← hadm]
    exact (Nat.mod_add_div _ _).symm
  have hprod : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 37) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  have hm : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 37) * v) (3 ^ D) := by
    change (2 ^ d + 2 ^ (d + 37) * v) % (3 ^ (D + 2)) = 3 ^ D % (3 ^ (D + 2))
    rw [← hprod, hu, show 3 ^ D * (1 + 9 * k) = 3 ^ D + 3 ^ (D + 2) * k by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left]
  have hternary := (Nat.ModEq.add_left_cancel' (2 ^ d) (hm.trans htest.symm)).cancel_left_of_coprime hcop
  have hparity : Nat.ModEq 2 v r := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hrodd).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop₂).mp ⟨hparity, hternary⟩
  change v % (2 * 3 ^ (D + 2)) = r % (2 * 3 ^ (D + 2)) at hboth
  rwa [Nat.mod_eq_of_lt hr] at hboth

private theorem clock37EarlyThirdUpperSplit {v : ℕ} (hr : v % 486 = 13) :
    v % 972 = 13 ∨ v % 972 = 499 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 972)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 972)
  omega

private theorem clock37EarlyBudgetCheck : ∀ D : Fin 11, 2 ≤ D.val →
    3 ^ D.val * triplingClockThirtySevenEarlyShallowPrice D.val ≤ 2 ^ (D.val - 3 + 37) := by decide

theorem triplingClockThirtySevenEarlyShallowBudget {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 37 * v) :
    triplingClockThirtySevenEarlyShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock37EarlyBudgetCheck ⟨D, by omega⟩ hlo
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D - 3 + 37 ≤ d + 37))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 37) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock37EarlyPure {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 37 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockThirtySevenEarlyShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (3 ^ (triplingClockThirtySevenEarlyShallowExponent D - 1) * v) := by
  by_cases h2 : D = 2
  · subst D
    have hd : d = 0 := by omega
    subst d
    have hr : v % 162 = 31 := clock37EarlyLowResidue (r := 31) hshape hadm hv
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hunit : v % 3 ≠ 0 := by rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 162), hr]; decide
    have hraw : 2 ^ 33 * v ≤ b := hprice
    have h9 := (triplingOddNine_of_unitWithBudget hp hW hv hunit hraw hbelow).symm
    have hrest := clock37EarlySecondComparison hp hW hr
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 31 ≤ 2 ^ 33)).trans hraw) hbelow
    exact h9.trans hrest
  have hr54 : v % 54 = 13 :=
    triplingUpperCofactorResidue (m := 3) (r := 13) (by omega) (by decide) hshape hv (by decide)
  by_cases h3 : D = 3
  · subst D
    have hraw : 2 ^ 32 * v ≤ b := hprice
    have hprefix : P v ↔ P (3 ^ 6 * v) := by
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      · have hr : v % 486 = 445 := clock37EarlyLowResidue (r := 445) hshape hadm hv
          (by decide) (by decide) (by decide) (by decide) (by decide)
        have hentry := clock37EarlyThirdLowerEntryComparison hp hW hr
          ((Nat.mul_le_mul_right v (by decide : 2 ^ 30 ≤ 2 ^ 32)).trans hraw) hbelow
        have hrest := clock37EarlyThirdLowerComparison hp hW hr
          ((Nat.mul_le_mul_right v (by decide : 2 ^ 27 ≤ 2 ^ 32)).trans hraw) hbelow
        exact hentry.trans hrest
      · have hr : v % 486 = 13 := clock37EarlyLowResidue (r := 13) hshape hadm hv
          (by decide) (by decide) (by decide) (by decide) (by decide)
        rcases clock37EarlyThirdUpperSplit hr with he | he
        · exact clock37EarlyThirdUpperOddComparison hp hW he hraw hbelow
        · exact clock37EarlyThirdUpperEvenComparison hp hW he hraw hbelow
    have hstart := clock37EarlyFromSix hp hW hv hr54
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 26 ≤ 2 ^ 32)).trans hraw) hbelow
    have hstop := clock37EarlyToFifteenComparison hp hW hr54
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 29 ≤ 2 ^ 32)).trans hraw) hbelow
    exact hprefix.trans (hstart.trans hstop)
  by_cases hlow : D ≤ 5
  · have hr : v % 162 = 67 :=
      triplingUpperCofactorResidue (m := 4) (r := 67) (by omega) (by decide) hshape hv (by decide)
    have hraw : 2 ^ 30 * v ≤ b := by
      simpa only [triplingClockThirtySevenEarlyShallowPrice, ite_eq_right h2,
        ite_eq_right h3, ite_eq_left hlow] using hprice
    have hstart := clock37EarlyFourthComparison hp hW hr hraw hbelow
    have hstop := clock37EarlyFromSix hp hW hv hr54
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 26 ≤ 2 ^ 30)).trans hraw) hbelow
    rcases (show D = 4 ∨ D = 5 by omega) with rfl | rfl <;> exact hstart.trans hstop
  by_cases h6 : D = 6
  · subst D
    have hr : v % 1458 = 67 :=
      triplingUpperCofactorResidue (m := 6) (r := 67) (by decide) (by decide) hshape hv (by decide)
    exact (clock37EarlySixthComparison hp hW hr hprice hbelow).trans
      ((clock37EarlyNineToTen hp hW hv hr54 hprice hbelow).trans
        (clock37EarlyToTwelveComparison hp hW hr hprice hbelow))
  have hres : v % 4374 = 2983 :=
    triplingUpperCofactorResidue (m := 7) (r := 2983) (by omega) (by decide) hshape hv (by decide)
  have hraw : 2 ^ 26 * v ≤ b := by
    simpa only [triplingClockThirtySevenEarlyShallowPrice, ite_eq_right h2,
      ite_eq_right h3, ite_eq_right hlow, ite_eq_right h6] using hprice
  have hstart := clock37EarlySeventhComparison hp hW hres hraw hbelow
  have hcontinue := clock37EarlyNineToTen hp hW hv hr54
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 24 ≤ 2 ^ 26)).trans hraw) hbelow
  rcases (show D = 7 ∨ D = 8 ∨ D = 9 ∨ D = 10 by omega) with rfl | rfl | rfl | rfl
  · exact hstart.trans hcontinue
  · exact hstart.trans hcontinue
  · exact hstart
  · exact hstart.trans (clock37EarlyToEightComparison hp hW hres hraw hbelow)

theorem triplingClockThirtySevenEarlyShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 37 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockThirtySevenEarlyShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (1 + 3 ^ triplingClockThirtySevenEarlyShallowExponent D * v) := by
  let E := triplingClockThirtySevenEarlyShallowExponent D
  have he : 1 ≤ E := by
    dsimp [E, triplingClockThirtySevenEarlyShallowExponent]
    split_ifs <;> decide
  have h := triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)
  have hterminal : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
    simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using h
  exact (clock37EarlyPure hp hW hlo hhi hphase hshape hv hadm hprice hbelow).trans hterminal.symm

private theorem clock37EarlyReference : ∀ D : Fin 11, 2 ≤ D.val →
    TriplingScaledClockReplay D.val 37 0 (triplingClockThirtySevenEarlyShallowExponent D.val) 1 1 := by decide

theorem triplingClockThirtySevenEarlyShallowLanding {D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hshape : 3 ^ D * u = 1 + 2 ^ 37 * v) :
    shortcutStep^[37] u = 1 + 3 ^ triplingClockThirtySevenEarlyShallowExponent D * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (37 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hland, hodds⟩ := clock37EarlyReference ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (Nat.zero_le D) hx hland hodds

private theorem clock37EarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem triplingAgreement_of_clockThirtySevenEarlyShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 37 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hshape
    omega
  have hleft := (clock37EarlyLabel hp (shortcutFork_halvings d u)).trans
    (clock37EarlyLabel hp (triplingClockThirtySevenEarlyShallowLanding hlo hhi hshape))
  have hcmp := triplingClockThirtySevenEarlyShallowComparison hp hW hlo hhi hphase hshape hv hadm
    (triplingClockThirtySevenEarlyShallowBudget hlo hhi hphase hshape) hbelow
  exact hleft.trans (hcmp.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 37) hphase hshape).symm)

#print axioms triplingPositive_nextPhaseFromTwentyTwo
#print axioms triplingClockThirtySevenEarlyShallowBudget
#print axioms triplingClockThirtySevenEarlyShallowComparison
#print axioms triplingClockThirtySevenEarlyShallowLanding
#print axioms triplingAgreement_of_clockThirtySevenEarlyShallow

end CollatzConjecture
