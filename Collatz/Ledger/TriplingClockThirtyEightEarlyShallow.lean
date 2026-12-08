import Collatz.Ledger.TriplingClockThirtyNineEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 700

private def clock38EarlySecondFamily : TriplingAffineCofactorFamily :=
  ⟨162, 137, 2 ^ 33, 9, 0, 3 ^ 18, 2⟩

private theorem clock38EarlySecondChecked :
    (⟨0, 0, [
    ⟨2525526, 12, 0, 3, false, 1, 12, true⟩,
    ⟨9865, 4, 0, 0, false, 9, 1, true⟩,
    ⟨19729, 5, 0, 0, false, 2, 3, true⟩,
    ⟨10100808, 14, 0, 3, false, 2, 11, false⟩,
    ⟨5050380, 13, 0, 1, false, 10, 9, false⟩,
    ⟨20201484, 15, 0, 1, false, 9, 11, false⟩,
    ⟨1292894406, 21, 0, 3, false, 9, 15, false⟩,
    ⟨10343153844, 24, 0, 3, false, 18, 21, false⟩,
    ⟨5171576842, 23, 0, 0, false, 21, 20, false⟩,
    ⟨46544191498, 23, 2, 0, false, 20, 20, false⟩,
    ⟨418897723402, 23, 4, 0, false, 20, 20, false⟩],
      (22, 0)⟩ : TriplingAffineCofactorChart).checked clock38EarlySecondFamily = true := by decide

private theorem clock38EarlySecondComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 137) (hprice : (2 ^ 33) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (9 * v) ↔ P (2 + 3 ^ 18 * v) := by
  simpa only [clock38EarlySecondFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock38EarlySecondChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock38EarlyThirdLowerFamily : TriplingAffineCofactorFamily :=
  ⟨486, 101, 2 ^ 33, 9, 0, 3 ^ 8, 2⟩

private theorem clock38EarlyThirdLowerChecked :
    (⟨0, 0, [
    ⟨620649, 12, 0, 3, false, 1, 12, true⟩,
    ⟨7273, 4, 1, 0, false, 9, 1, true⟩,
    ⟨155145, 10, 0, 1, false, 2, 8, false⟩,
    ⟨9928764, 16, 0, 3, false, 7, 13, false⟩,
    ⟨4964358, 15, 0, 1, false, 13, 12, false⟩],
      (14, 0)⟩ : TriplingAffineCofactorChart).checked clock38EarlyThirdLowerFamily = true := by decide

private theorem clock38EarlyThirdLowerComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 101) (hprice : (2 ^ 33) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (9 * v) ↔ P (2 + 3 ^ 8 * v) := by
  simpa only [clock38EarlyThirdLowerFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock38EarlyThirdLowerChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock38EarlyThirdUpperOddFamily : TriplingAffineCofactorFamily :=
  ⟨972, 371, 9 * 2 ^ 30, 1, 0, 3 ^ 8, 2⟩

private theorem clock38EarlyThirdUpperOddChecked :
    (⟨0, 0, [
    ⟨9117693, 15, 0, 2, false, 0, 13, true⟩,
    ⟨18235377, 16, 0, 2, false, 2, 3, true⟩,
    ⟨9117684, 15, 0, 4, true, 16, 15, true⟩,
    ⟨569862, 11, 0, 3, false, 4, 0, false⟩,
    ⟨2279430, 13, 0, 2, false, 0, 2, true⟩,
    ⟨72941580, 18, 0, 3, false, 3, 8, true⟩],
      (16, 0)⟩ : TriplingAffineCofactorChart).checked clock38EarlyThirdUpperOddFamily = true := by decide

private theorem clock38EarlyThirdUpperOddComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 371) (hprice : (9 * 2 ^ 30) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 3 ^ 8 * v) := by
  simpa only [clock38EarlyThirdUpperOddFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock38EarlyThirdUpperOddChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock38EarlyThirdUpperEvenFamily : TriplingAffineCofactorFamily :=
  ⟨972, 857, 9 * 2 ^ 30, 1, 0, 3 ^ 8, 2⟩

private theorem clock38EarlyThirdUpperEvenChecked :
    (⟨0, 0, [
    ⟨21061629, 15, 0, 2, false, 0, 13, true⟩,
    ⟨336986010, 19, 0, 2, false, 2, 6, false⟩,
    ⟨21061620, 15, 0, 4, true, 19, 15, true⟩,
    ⟨1316358, 11, 0, 3, false, 4, 0, false⟩,
    ⟨5265414, 13, 0, 2, false, 0, 2, true⟩,
    ⟨168493068, 18, 0, 3, false, 3, 8, true⟩],
      (16, 0)⟩ : TriplingAffineCofactorChart).checked clock38EarlyThirdUpperEvenFamily = true := by decide

private theorem clock38EarlyThirdUpperEvenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 857) (hprice : (9 * 2 ^ 30) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 3 ^ 8 * v) := by
  simpa only [clock38EarlyThirdUpperEvenFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock38EarlyThirdUpperEvenChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock38EarlyFourthFamily : TriplingAffineCofactorFamily :=
  ⟨162, 155, 2 ^ 31, 1, 0, 3 ^ 8, 2⟩

private theorem clock38EarlyFourthChecked :
    (⟨0, 0, [
    ⟨22855689, 15, 0, 4, true, 0, 14, true⟩,
    ⟨5713929, 13, 0, 3, false, 2, 0, true⟩,
    ⟨22855698, 15, 0, 2, false, 0, 2, false⟩],
      (14, 0)⟩ : TriplingAffineCofactorChart).checked clock38EarlyFourthFamily = true := by decide

private theorem clock38EarlyFourthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 155) (hprice : (2 ^ 31) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 3 ^ 8 * v) := by
  simpa only [clock38EarlyFourthFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock38EarlyFourthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock38EarlySixthFamily : TriplingAffineCofactorFamily :=
  ⟨1458, 1127, 2 ^ 25, 1, 0, 3 ^ 11, 2⟩

private theorem clock38EarlySixthChecked :
    (⟨0, 0, [
    ⟨2308096, 12, 0, 0, false, 0, 11, false⟩,
    ⟨147718137, 18, 0, 1, true, 0, 6, false⟩,
    ⟨302526758826, 29, 0, 2, true, 16, 27, false⟩,
    ⟨18907922430, 25, 0, 2, true, 7, 3, false⟩],
      (24, 0)⟩ : TriplingAffineCofactorChart).checked clock38EarlySixthFamily = true := by decide

private theorem clock38EarlySixthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 1127) (hprice : (2 ^ 25) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 3 ^ 11 * v) := by
  simpa only [clock38EarlySixthFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock38EarlySixthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock38EarlySeventhFamily : TriplingAffineCofactorFamily :=
  ⟨4374, 2585, 2 ^ 27, 1, 0, 3 ^ 11, 2⟩

private theorem clock38EarlySeventhChecked :
    (⟨0, 0, [
    ⟨225880734, 19, 0, 1, false, 0, 18, false⟩,
    ⟨14456367678, 25, 0, 1, true, 15, 21, false⟩,
    ⟨925207538304, 31, 0, 1, true, 20, 26, false⟩],
      (30, 0)⟩ : TriplingAffineCofactorChart).checked clock38EarlySeventhFamily = true := by decide

private theorem clock38EarlySeventhComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 2585) (hprice : (2 ^ 27) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 3 ^ 11 * v) := by
  simpa only [clock38EarlySeventhFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock38EarlySeventhChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock38EarlyToTwelveFamily : TriplingAffineCofactorFamily :=
  ⟨1458, 1127, 2 ^ 25, 3 ^ 12, 2, 3 ^ 14, 2⟩

private theorem clock38EarlyToTwelveChecked :
    (⟨0, 0, [
    ⟨151263379458, 28, 0, 2, false, 0, 27, false⟩],
      (27, 0)⟩ : TriplingAffineCofactorChart).checked clock38EarlyToTwelveFamily = true := by decide

private theorem clock38EarlyToTwelveComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 1127) (hprice : (2 ^ 25) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 + 3 ^ 12 * v) ↔ P (2 + 3 ^ 14 * v) := by
  simpa only [clock38EarlyToTwelveFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock38EarlyToTwelveChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock38EarlyToEightFamily : TriplingAffineCofactorFamily :=
  ⟨4374, 2585, 2 ^ 27, 3 ^ 11, 2, 3 ^ 10, 2⟩

private theorem clock38EarlyToEightChecked :
    (⟨0, 0, [
    ⟨1807045975, 22, 0, 0, true, 0, 21, false⟩],
      (21, 0)⟩ : TriplingAffineCofactorChart).checked clock38EarlyToEightFamily = true := by decide

private theorem clock38EarlyToEightComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 2585) (hprice : (2 ^ 27) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 + 3 ^ 11 * v) ↔ P (2 + 3 ^ 10 * v) := by
  simpa only [clock38EarlyToEightFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock38EarlyToEightChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock38EarlySixToEightFamily : TriplingAffineCofactorFamily :=
  ⟨54, 47, 2 ^ 23, 3 ^ 8, 2, 3 ^ 10, 2⟩

private theorem clock38EarlySixToEightChecked :
    (⟨0, 0, [
    ⟨5322577500, 23, 0, 3, false, 0, 22, false⟩,
    ⟨41582611, 16, 0, 0, true, 21, 14, false⟩],
      (15, 0)⟩ : TriplingAffineCofactorChart).checked clock38EarlySixToEightFamily = true := by decide

private theorem clock38EarlySixToEightComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 47) (hprice : (2 ^ 23) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 + 3 ^ 8 * v) ↔ P (2 + 3 ^ 10 * v) := by
  simpa only [clock38EarlySixToEightFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock38EarlySixToEightChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock38EarlyElevenToThirteenFamily : TriplingAffineCofactorFamily :=
  ⟨54, 47, 2 ^ 27, 3 ^ 13, 2, 3 ^ 15, 2⟩

private theorem clock38EarlyElevenToThirteenChecked :
    (⟨0, 0, [
    ⟨5322571786, 23, 0, 0, false, 0, 22, false⟩],
      (22, 0)⟩ : TriplingAffineCofactorChart).checked clock38EarlyElevenToThirteenFamily = true := by decide

private theorem clock38EarlyElevenToThirteenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 47) (hprice : (2 ^ 27) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 + 3 ^ 13 * v) ↔ P (2 + 3 ^ 15 * v) := by
  simpa only [clock38EarlyElevenToThirteenFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock38EarlyElevenToThirteenChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock38EarlyToFifteenFamily : TriplingAffineCofactorFamily :=
  ⟨54, 47, 2 ^ 30, 3 ^ 15, 2, 3 ^ 17, 2⟩

private theorem clock38EarlyToFifteenChecked :
    (⟨0, 0, [
    ⟨47903145994, 23, 2, 0, false, 0, 22, false⟩],
      (22, 0)⟩ : TriplingAffineCofactorChart).checked clock38EarlyToFifteenFamily = true := by decide

private theorem clock38EarlyToFifteenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 47) (hprice : (2 ^ 30) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 + 3 ^ 15 * v) ↔ P (2 + 3 ^ 17 * v) := by
  simpa only [clock38EarlyToFifteenFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock38EarlyToFifteenChecked hr
      (Nat.mod_one _).symm hprice hbelow

def triplingPositiveMixedTwentyTwoBase (i v : ℕ) : ℕ := 22 + 2 ^ (2 * i + 4) * (3 * v)

/-- The references 22 and 197 join adjacent mixed phases with one
comparison, whenever the indicated helper is admissible and funded. -/
theorem triplingPositive_nextMixedFromTwentyTwo {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b i v : ℕ} (hi : 8 ≤ i) (hv : Odd v)
    (hmod : triplingPositiveMixedTwentyTwoBase i v % 9 = 1)
    (hprice : W (triplingPositiveMixedTwentyTwoBase i v) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ (i + 2) * v) ↔ P (2 + 3 ^ (i + 3) * v) := by
  have h := triplingPositive_mixedAnchorBridge hp (A := 22) (H := 2 * i + 4) (m := 1)
    (l := 11) (r := 19) (ol := 4) (or := 7) (kl := i - 4) (kr := i - 8)
    (il := i) (ir := i + 1) (el := 1) (er := 1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by simpa only [triplingPositiveMixedTwentyTwoBase, pow_one] using hmod)
    (by simpa only [triplingPositiveMixedTwentyTwoBase, pow_one] using hprice) hbelow
  simpa only [triplingMixedPhaseLabel, one_ne_zero, ite_false, show i + 1 + 2 = i + 3 by omega] using h

private theorem clock38EarlyMixedStep {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b i v : ℕ} (hi : 8 ≤ i) (hmax : i ≤ 10) (hv : Odd v) (hr : v % 54 = 47)
    (hbudget : (23 + 2 ^ (2 * i + 4) * 3) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ (i + 2) * v) ↔ P (2 + 3 ^ (i + 3) * v) := by
  let c := triplingPositiveMixedTwentyTwoBase i v
  have h27 : Nat.ModEq 27 v 20 := by
    change v % 27 = 20
    rw [← Nat.mod_mod_of_dvd v (by decide : 27 ∣ 54), hr]
  have h81 : c % 81 = triplingPositiveMixedTwentyTwoBase i 20 % 81 :=
    ((h27.mul_left' 3).mul_left (2 ^ (2 * i + 4))).add_left 22
  have hmod : c % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 81), h81]
    interval_cases i <;> decide
  have h16 : c % 16 = 6 := by
    obtain ⟨k, hk⟩ := (show 16 ∣ (2 : ℕ) ^ (2 * i + 4) from Nat.pow_dvd_pow 2 (by omega : 4 ≤ 2 * i + 4))
    dsimp only [c, triplingPositiveMixedTwentyTwoBase]
    rw [hk, mul_assoc]
    omega
  have hev : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have avoid (r : ℕ) (hr : triplingPositiveMixedTwentyTwoBase i 20 % 81 ≠ r % 81) : c % 243 ≠ r := by
    intro he
    apply hr
    rw [← h81, ← Nat.mod_mod_of_dvd c (by decide : 81 ∣ 243), he]
  have h1 : c % 243 ≠ 1 := avoid 1 (by interval_cases i <;> decide)
  have h17 : c % 243 ≠ 226 := avoid 226 (by interval_cases i <;> decide)
  have hrank := triplingEvenHelper_weight_of_residues hW hev (by omega) (by omega) h1 h17
  have hsize : c ≤ (22 + 2 ^ (2 * i + 4) * 3) * v := by
    unfold c triplingPositiveMixedTwentyTwoBase
    rw [add_mul, mul_assoc]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  have hcost := hsize.trans_lt ((Nat.mul_lt_mul_of_pos_right (by omega :
    22 + 2 ^ (2 * i + 4) * 3 < 23 + 2 ^ (2 * i + 4) * 3) hv.pos).trans_le hbudget)
  exact triplingPositive_nextMixedFromTwentyTwo hp hi hv hmod
    (hrank.le.trans_lt (hcost.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))) hbelow

private theorem clock38EarlyFromSix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 54 = 47) (hbudget : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 + 3 ^ 8 * v) ↔ P (2 + 3 ^ 15 * v) := by
  have hstart := clock38EarlySixToEightComparison hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 23 ≤ 2 ^ 27)).trans hbudget) hbelow
  have hstep (i : ℕ) (hi : 8 ≤ i) (hmax : i ≤ 10) :
      P (2 + 3 ^ (i + 2) * v) ↔ P (2 + 3 ^ (i + 3) * v) := by
    have hc : 23 + 2 ^ (2 * i + 4) * 3 ≤ 2 ^ 27 := by interval_cases i <;> decide
    exact clock38EarlyMixedStep hp hW hi hmax hv hr ((Nat.mul_le_mul_right v hc).trans hbudget) hbelow
  have hstop := clock38EarlyElevenToThirteenComparison hp hW hr hbudget hbelow
  exact hstart.trans ((hstep 8 (by decide) (by decide)).trans ((hstep 9 (by decide) (by decide)).trans
    ((hstep 10 (by decide) (by decide)).trans hstop)))

private theorem clock38EarlyNineToTen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 54 = 47) (hprice : 2 ^ 25 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 + 3 ^ 11 * v) ↔ P (2 + 3 ^ 12 * v) :=
  clock38EarlyMixedStep hp hW (i := 9) (by decide) (by decide) hv hr
    ((Nat.mul_le_mul_right v (by decide : 23 + 2 ^ (2 * 9 + 4) * 3 ≤ 2 ^ 25)).trans hprice) hbelow

def triplingClockThirtyEightEarlyShallowExponent (D : ℕ) : ℕ :=
  if D = 2 then 18 else if D = 3 then 17 else if D ≤ 5 then 15 else
    if D = 6 then 14 else if D ≤ 8 then 12 else if D = 9 then 11 else 10

def triplingClockThirtyEightEarlyShallowPrice (D : ℕ) : ℕ :=
  if D = 2 then 2 ^ 33 else if D = 3 then 9 * 2 ^ 30 else if D ≤ 5 then 2 ^ 31 else
    if D = 6 then 2 ^ 25 else 2 ^ 27

private theorem clock38EarlyLowResidue {d D u v r : ℕ}
    (hshape : 3 ^ D * u = 1 + 2 ^ 38 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hr : r < 2 * 3 ^ (D + 2)) (hrodd : Odd r)
    (hcop : Nat.Coprime (3 ^ (D + 2)) (2 ^ (d + 38))) (hcop₂ : Nat.Coprime 2 (3 ^ (D + 2)))
    (htest : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 38) * r) (3 ^ D)) :
    v % (2 * 3 ^ (D + 2)) = r := by
  let k := (2 ^ d * u) / 9
  have hu : 2 ^ d * u = 1 + 9 * k := by
    dsimp [k]
    rw [← hadm]
    exact (Nat.mod_add_div _ _).symm
  have hprod : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 38) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  have hm : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 38) * v) (3 ^ D) := by
    change (2 ^ d + 2 ^ (d + 38) * v) % (3 ^ (D + 2)) = 3 ^ D % (3 ^ (D + 2))
    rw [← hprod, hu, show 3 ^ D * (1 + 9 * k) = 3 ^ D + 3 ^ (D + 2) * k by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left]
  have hternary := (Nat.ModEq.add_left_cancel' (2 ^ d) (hm.trans htest.symm)).cancel_left_of_coprime hcop
  have hparity : Nat.ModEq 2 v r := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hrodd).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop₂).mp ⟨hparity, hternary⟩
  change v % (2 * 3 ^ (D + 2)) = r % (2 * 3 ^ (D + 2)) at hboth
  rwa [Nat.mod_eq_of_lt hr] at hboth

private theorem clock38EarlyThirdUpperSplit {v : ℕ} (hr : v % 486 = 371) :
    v % 972 = 371 ∨ v % 972 = 857 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 972)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 972)
  omega

private theorem clock38EarlyBudgetCheck : ∀ D : Fin 11, 2 ≤ D.val →
    3 ^ D.val * triplingClockThirtyEightEarlyShallowPrice D.val ≤ 2 ^ (D.val - 3 + 38) := by decide

theorem triplingClockThirtyEightEarlyShallowBudget {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 38 * v) :
    triplingClockThirtyEightEarlyShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock38EarlyBudgetCheck ⟨D, by omega⟩ hlo
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D - 3 + 38 ≤ d + 38))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 38) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

theorem triplingClockThirtyEightEarlyShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 38 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockThirtyEightEarlyShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + 3 ^ triplingClockThirtyEightEarlyShallowExponent D * v) := by
  have h18 : v % 18 = 11 :=
    triplingUpperCofactorResidue (m := 2) (r := 11) hlo (by decide) hshape hv (by decide)
  have hunit : v % 3 ≠ 0 := by rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 18), h18]; decide
  by_cases h2 : D = 2
  · subst D
    have hd : d = 0 := by omega
    subst d
    have hr : v % 162 = 137 := clock38EarlyLowResidue (r := 137) hshape hadm hv
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact (triplingOddNine_of_unitWithBudget hp hW hv hunit hprice hbelow).symm.trans
      (clock38EarlySecondComparison hp hW hr hprice hbelow)
  have hr54 : v % 54 = 47 :=
    triplingUpperCofactorResidue (m := 3) (r := 47) (by omega) (by decide) hshape hv (by decide)
  by_cases h3 : D = 3
  · subst D
    have hraw : 9 * 2 ^ 30 * v ≤ b := hprice
    have hprefix : P v ↔ P (2 + 3 ^ 8 * v) := by
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      · have hr : v % 486 = 101 := clock38EarlyLowResidue (r := 101) hshape hadm hv
          (by decide) (by decide) (by decide) (by decide) (by decide)
        have hbudget := (Nat.mul_le_mul_right v (by decide : 2 ^ 33 ≤ 9 * 2 ^ 30)).trans hraw
        exact (triplingOddNine_of_unitWithBudget hp hW hv hunit hbudget hbelow).symm.trans
          (clock38EarlyThirdLowerComparison hp hW hr hbudget hbelow)
      · have hr : v % 486 = 371 := clock38EarlyLowResidue (r := 371) hshape hadm hv
          (by decide) (by decide) (by decide) (by decide) (by decide)
        rcases clock38EarlyThirdUpperSplit hr with he | he
        · exact clock38EarlyThirdUpperOddComparison hp hW he hraw hbelow
        · exact clock38EarlyThirdUpperEvenComparison hp hW he hraw hbelow
    have hstart := clock38EarlyFromSix hp hW hv hr54
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 27 ≤ 9 * 2 ^ 30)).trans hraw) hbelow
    have hstop := clock38EarlyToFifteenComparison hp hW hr54
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 30 ≤ 9 * 2 ^ 30)).trans hraw) hbelow
    exact hprefix.trans (hstart.trans hstop)
  by_cases hlow : D ≤ 5
  · have hr : v % 162 = 155 :=
      triplingUpperCofactorResidue (m := 4) (r := 155) (by omega) (by decide) hshape hv (by decide)
    have hraw : 2 ^ 31 * v ≤ b := by
      simpa only [triplingClockThirtyEightEarlyShallowPrice, ite_eq_right h2,
        ite_eq_right h3, ite_eq_left hlow] using hprice
    have hstart := clock38EarlyFourthComparison hp hW hr hraw hbelow
    have hstop := clock38EarlyFromSix hp hW hv hr54
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 27 ≤ 2 ^ 31)).trans hraw) hbelow
    rcases (show D = 4 ∨ D = 5 by omega) with rfl | rfl <;> exact hstart.trans hstop
  by_cases h6 : D = 6
  · subst D
    have hr : v % 1458 = 1127 :=
      triplingUpperCofactorResidue (m := 6) (r := 1127) (by decide) (by decide) hshape hv (by decide)
    exact (clock38EarlySixthComparison hp hW hr hprice hbelow).trans
      ((clock38EarlyNineToTen hp hW hv hr54 hprice hbelow).trans
        (clock38EarlyToTwelveComparison hp hW hr hprice hbelow))
  have hres : v % 4374 = 2585 :=
    triplingUpperCofactorResidue (m := 7) (r := 2585) (by omega) (by decide) hshape hv (by decide)
  have hraw : 2 ^ 27 * v ≤ b := by
    simpa only [triplingClockThirtyEightEarlyShallowPrice, ite_eq_right h2,
      ite_eq_right h3, ite_eq_right hlow, ite_eq_right h6] using hprice
  have hstart := clock38EarlySeventhComparison hp hW hres hraw hbelow
  have hcontinue := clock38EarlyNineToTen hp hW hv hr54
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 25 ≤ 2 ^ 27)).trans hraw) hbelow
  rcases (show D = 7 ∨ D = 8 ∨ D = 9 ∨ D = 10 by omega) with rfl | rfl | rfl | rfl
  · exact hstart.trans hcontinue
  · exact hstart.trans hcontinue
  · exact hstart
  · exact hstart.trans (clock38EarlyToEightComparison hp hW hres hraw hbelow)

private theorem clock38EarlyReference : ∀ D : Fin 11, 2 ≤ D.val →
    TriplingScaledClockReplay D.val 38 0 (triplingClockThirtyEightEarlyShallowExponent D.val) 2 1 := by decide

theorem triplingClockThirtyEightEarlyShallowLanding {D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hshape : 3 ^ D * u = 1 + 2 ^ 38 * v) :
    shortcutStep^[38] u = 2 + 3 ^ triplingClockThirtyEightEarlyShallowExponent D * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (38 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hland, hodds⟩ := clock38EarlyReference ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (Nat.zero_le D) hx hland hodds

private theorem clock38EarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem triplingAgreement_of_clockThirtyEightEarlyShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 38 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hshape
    omega
  have hleft := (clock38EarlyLabel hp (shortcutFork_halvings d u)).trans
    (clock38EarlyLabel hp (triplingClockThirtyEightEarlyShallowLanding hlo hhi hshape))
  have hcmp := triplingClockThirtyEightEarlyShallowComparison hp hW hlo hhi hphase hshape hv hadm
    (triplingClockThirtyEightEarlyShallowBudget hlo hhi hphase hshape) hbelow
  exact hleft.trans (hcmp.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 38) hphase hshape).symm)

#print axioms triplingPositive_nextMixedFromTwentyTwo
#print axioms triplingClockThirtyEightEarlyShallowBudget
#print axioms triplingClockThirtyEightEarlyShallowComparison
#print axioms triplingClockThirtyEightEarlyShallowLanding
#print axioms triplingAgreement_of_clockThirtyEightEarlyShallow

end CollatzConjecture
