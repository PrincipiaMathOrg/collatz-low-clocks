import Collatz.Ledger.TriplingClockThirtyNineEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 700

private def clock36EarlySecondNineFamily : TriplingAffineCofactorFamily :=
  ⟨162, 143, 2 ^ 29, 1, 0, 9, 0⟩

private theorem clock36EarlySecondNineChecked :
    (⟨0, 0, [
    ⟨1320732, 11, 0, 3, false, 1, 11, true⟩,
    ⟨20631, 5, 0, 1, false, 11, 5, true⟩,
    ⟨41259, 6, 0, 1, false, 2, 3, true⟩,
    ⟨329589, 9, 0, 4, false, 6, 9, true⟩,
    ⟨659097, 10, 0, 4, false, 2, 3, true⟩,
    ⟨329535, 9, 0, 3, false, 4, 3, true⟩],
      (9, 1)⟩ : TriplingAffineCofactorChart).checked clock36EarlySecondNineFamily = true := by decide

private theorem clock36EarlySecondNineComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 143) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (9 * v) := by
  simpa only [clock36EarlySecondNineFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlySecondNineChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlyThirdNineAFamily : TriplingAffineCofactorFamily :=
  ⟨1458, 161, 2 ^ 29, 1, 0, 9, 0⟩

private theorem clock36EarlyThirdNineAChecked :
    (⟨0, 0, [
    ⟨164835, 11, 0, 4, true, 0, 10, true⟩,
    ⟨1319031, 14, 0, 3, false, 4, 7, true⟩,
    ⟨8695, 2, 3, 0, true, 13, 1, true⟩,
    ⟨5797, 3, 2, 0, true, 1, 2, true⟩],
      (3, 1)⟩ : TriplingAffineCofactorChart).checked clock36EarlyThirdNineAFamily = true := by decide

private theorem clock36EarlyThirdNineAComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 161) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (9 * v) := by
  simpa only [clock36EarlyThirdNineAFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlyThirdNineAChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlyThirdNineBFamily : TriplingAffineCofactorFamily :=
  ⟨1458, 647, 2 ^ 29, 1, 0, 9, 0⟩

private theorem clock36EarlyThirdNineBChecked :
    (⟨0, 0, [
    ⟨2649942, 13, 0, 3, false, 0, 12, true⟩,
    ⟨2649996, 13, 0, 4, true, 10, 10, true⟩,
    ⟨5300343, 14, 0, 3, false, 6, 7, true⟩,
    ⟨34939, 2, 3, 0, true, 13, 1, true⟩,
    ⟨23293, 3, 2, 0, true, 1, 2, true⟩],
      (3, 1)⟩ : TriplingAffineCofactorChart).checked clock36EarlyThirdNineBFamily = true := by decide

private theorem clock36EarlyThirdNineBComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 647) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (9 * v) := by
  simpa only [clock36EarlyThirdNineBFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlyThirdNineBChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlyThirdNineCFamily : TriplingAffineCofactorFamily :=
  ⟨1458, 1133, 2 ^ 29, 1, 0, 9, 0⟩

private theorem clock36EarlyThirdNineCChecked :
    (⟨0, 0, [
    ⟨4640598, 13, 0, 3, false, 0, 12, true⟩,
    ⟨18127, 5, 0, 0, false, 9, 1, true⟩,
    ⟨9280980, 14, 0, 4, true, 2, 11, true⟩,
    ⟨18563337, 15, 0, 4, true, 7, 8, true⟩],
      (15, 1)⟩ : TriplingAffineCofactorChart).checked clock36EarlyThirdNineCFamily = true := by decide

private theorem clock36EarlyThirdNineCComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 1133) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (9 * v) := by
  simpa only [clock36EarlyThirdNineCFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlyThirdNineCChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlyFiveToSevenFamily : TriplingAffineCofactorFamily :=
  ⟨162, 53, 2 ^ 19, 3 ^ 7, 2, 3 ^ 9, 2⟩

private theorem clock36EarlyFiveToSevenChecked :
    (⟨0, 0, [
    ⟨31260762, 17, 0, 3, false, 0, 16, false⟩,
    ⟨62521398, 18, 0, 2, false, 12, 13, false⟩,
    ⟨15630355, 16, 0, 0, true, 10, 8, false⟩],
      (15, 0)⟩ : TriplingAffineCofactorChart).checked clock36EarlyFiveToSevenFamily = true := by decide

/-- The mixed labels of indices five and seven share three funded helpers. -/
theorem triplingPositive_mixedFiveToSevenOfResidue53 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 53) (hprice : 2 ^ 19 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 7 * v) ↔ P (2 + 3 ^ 9 * v) := by
  simpa only [clock36EarlyFiveToSevenFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlyFiveToSevenChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlyThirdLowerFamily : TriplingAffineCofactorFamily :=
  ⟨486, 161, 2 ^ 13, 9, 0, 3 ^ 7, 2⟩

private theorem clock36EarlyThirdLowerChecked :
    (⟨0, 0, [
    ⟨1978596, 13, 0, 2, false, 1, 13, false⟩,
    ⟨247302, 10, 0, 2, false, 10, 7, false⟩,
    ⟨494595, 11, 0, 2, false, 3, 4, false⟩,
    ⟨1978374, 13, 0, 1, false, 0, 2, false⟩],
      (12, 0)⟩ : TriplingAffineCofactorChart).checked clock36EarlyThirdLowerFamily = true := by decide

private theorem clock36EarlyThirdLowerComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 161) (hprice : 2 ^ 13 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (9 * v) ↔ P (2 + 3 ^ 7 * v) := by
  simpa only [clock36EarlyThirdLowerFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlyThirdLowerChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlyFiveToSevenFullCapFamily : TriplingAffineCofactorFamily :=
  ⟨54, 53, 2 ^ 30, 3 ^ 7, 2, 3 ^ 9, 2⟩

private theorem clock36EarlyFiveToSevenFullCapChecked :
    (⟨0, 0, [
    ⟨51517, 3, 2, 0, true, 0, 2, true⟩,
    ⟨5861412, 13, 0, 2, false, 0, 10, false⟩,
    ⟨23445540, 15, 0, 2, false, 9, 11, false⟩,
    ⟨46891065, 16, 0, 1, true, 9, 10, false⟩],
      (15, 0)⟩ : TriplingAffineCofactorChart).checked clock36EarlyFiveToSevenFullCapFamily = true := by decide

/-- The weaker ternary guard suffices if the first comparison receives the full cap. -/
theorem triplingPositive_mixedFiveToSevenOfResidue53WithFullCap {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 53) (hprice : 2 ^ 30 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 7 * v) ↔ P (2 + 3 ^ 9 * v) := by
  simpa only [clock36EarlyFiveToSevenFullCapFamily, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlyFiveToSevenFullCapChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlySecondHighFamily : TriplingAffineCofactorFamily :=
  ⟨162, 143, 2 ^ 30, 3 ^ 10, 0, 3 ^ 17, 2⟩

private theorem clock36EarlySecondHighChecked :
    (⟨0, 0, [
    ⟨2699034634, 22, 0, 0, false, 1, 22, false⟩,
    ⟨86369107980, 27, 0, 1, false, 20, 25, false⟩,
    ⟨30743691283, 16, 6, 0, true, 19, 8, false⟩,
    ⟨145747869706, 23, 3, 0, false, 13, 20, false⟩],
      (22, 0)⟩ : TriplingAffineCofactorChart).checked clock36EarlySecondHighFamily = true := by decide

private theorem clock36EarlySecondHighComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 143) (hprice : 2 ^ 30 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 10 * v) ↔ P (2 + 3 ^ 17 * v) := by
  simpa only [clock36EarlySecondHighFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlySecondHighChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlyThirdUpperEvenFamily : TriplingAffineCofactorFamily :=
  ⟨972, 269, 2 ^ 31, 1, 0, 3 ^ 7, 2⟩

private theorem clock36EarlyThirdUpperEvenChecked :
    (⟨0, 0, [
    ⟨1652733, 13, 0, 2, false, 0, 11, true⟩,
    ⟨26443674, 17, 0, 2, false, 2, 6, false⟩,
    ⟨1652724, 13, 0, 4, true, 17, 13, true⟩,
    ⟨103302, 9, 0, 3, false, 4, 0, false⟩,
    ⟨413190, 11, 0, 2, false, 0, 2, true⟩,
    ⟨13221900, 16, 0, 3, false, 3, 8, true⟩],
      (14, 0)⟩ : TriplingAffineCofactorChart).checked clock36EarlyThirdUpperEvenFamily = true := by decide

private theorem clock36EarlyThirdUpperEvenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 269) (hprice : 2 ^ 31 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 7 * v) := by
  simpa only [clock36EarlyThirdUpperEvenFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlyThirdUpperEvenChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlyThirdUpperOddFamily : TriplingAffineCofactorFamily :=
  ⟨972, 755, 2 ^ 31, 1, 0, 3 ^ 7, 2⟩

private theorem clock36EarlyThirdUpperOddChecked :
    (⟨0, 0, [
    ⟨4638717, 13, 0, 2, false, 0, 11, true⟩,
    ⟨9277425, 14, 0, 2, false, 2, 3, true⟩,
    ⟨4638708, 13, 0, 4, true, 14, 13, true⟩,
    ⟨289926, 9, 0, 3, false, 4, 0, false⟩,
    ⟨1159686, 11, 0, 2, false, 0, 2, true⟩,
    ⟨37109772, 16, 0, 3, false, 3, 8, true⟩],
      (14, 0)⟩ : TriplingAffineCofactorChart).checked clock36EarlyThirdUpperOddFamily = true := by decide

private theorem clock36EarlyThirdUpperOddComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 755) (hprice : 2 ^ 31 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 7 * v) := by
  simpa only [clock36EarlyThirdUpperOddFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlyThirdUpperOddChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlyFourthFamily : TriplingAffineCofactorFamily :=
  ⟨162, 53, 2 ^ 29, 1, 0, 3 ^ 7, 2⟩

private theorem clock36EarlyFourthChecked :
    (⟨0, 0, [
    ⟨1953801, 13, 0, 4, true, 0, 12, true⟩,
    ⟨488457, 11, 0, 3, false, 2, 0, true⟩,
    ⟨1953810, 13, 0, 2, false, 0, 2, false⟩],
      (12, 0)⟩ : TriplingAffineCofactorChart).checked clock36EarlyFourthFamily = true := by decide

private theorem clock36EarlyFourthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 53) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 7 * v) := by
  simpa only [clock36EarlyFourthFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlyFourthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlySeventhFamily : TriplingAffineCofactorFamily :=
  ⟨4374, 3779, 2 ^ 25, 1, 0, 3 ^ 10, 2⟩

private theorem clock36EarlySeventhChecked :
    (⟨0, 0, [
    ⟨82553502, 17, 0, 1, false, 0, 16, false⟩,
    ⟨5283424830, 23, 0, 1, true, 15, 21, false⟩,
    ⟨338139196032, 29, 0, 1, true, 20, 26, false⟩],
      (28, 0)⟩ : TriplingAffineCofactorChart).checked clock36EarlySeventhFamily = true := by decide

private theorem clock36EarlySeventhComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 3779) (hprice : 2 ^ 25 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 10 * v) := by
  simpa only [clock36EarlySeventhFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlySeventhChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlySevenToEightFamily : TriplingAffineCofactorFamily :=
  ⟨54, 53, 2 ^ 20, 3 ^ 9, 2, 3 ^ 10, 2⟩

private theorem clock36EarlySevenToEightChecked :
    (⟨0, 0, [
    ⟨375128262, 19, 0, 2, false, 0, 18, false⟩],
      (18, 0)⟩ : TriplingAffineCofactorChart).checked clock36EarlySevenToEightFamily = true := by decide

private theorem clock36EarlySevenToEightComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 53) (hprice : 2 ^ 20 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 9 * v) ↔ P (2 + 3 ^ 10 * v) := by
  simpa only [clock36EarlySevenToEightFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlySevenToEightChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlyEightToNineFamily : TriplingAffineCofactorFamily :=
  ⟨54, 53, 2 ^ 22, 3 ^ 10, 2, 3 ^ 11, 2⟩

private theorem clock36EarlyEightToNineChecked :
    (⟨0, 0, [
    ⟨1500512454, 21, 0, 2, false, 0, 20, false⟩],
      (20, 0)⟩ : TriplingAffineCofactorChart).checked clock36EarlyEightToNineFamily = true := by decide

private theorem clock36EarlyEightToNineComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 53) (hprice : 2 ^ 22 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 10 * v) ↔ P (2 + 3 ^ 11 * v) := by
  simpa only [clock36EarlyEightToNineFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlyEightToNineChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlyNineToTenFamily : TriplingAffineCofactorFamily :=
  ⟨54, 53, 2 ^ 24, 3 ^ 11, 2, 3 ^ 12, 2⟩

private theorem clock36EarlyNineToTenChecked :
    (⟨0, 0, [
    ⟨6002049222, 23, 0, 2, false, 0, 22, false⟩],
      (22, 0)⟩ : TriplingAffineCofactorChart).checked clock36EarlyNineToTenFamily = true := by decide

private theorem clock36EarlyNineToTenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 53) (hprice : 2 ^ 24 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 11 * v) ↔ P (2 + 3 ^ 12 * v) := by
  simpa only [clock36EarlyNineToTenFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlyNineToTenChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlyTenToTwelveFamily : TriplingAffineCofactorFamily :=
  ⟨54, 53, 2 ^ 25, 3 ^ 12, 2, 3 ^ 14, 2⟩

private theorem clock36EarlyTenToTwelveChecked :
    (⟨0, 0, [
    ⟨1500512266, 21, 0, 0, false, 0, 20, false⟩],
      (20, 0)⟩ : TriplingAffineCofactorChart).checked clock36EarlyTenToTwelveFamily = true := by decide

private theorem clock36EarlyTenToTwelveComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 53) (hprice : 2 ^ 25 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 12 * v) ↔ P (2 + 3 ^ 14 * v) := by
  simpa only [clock36EarlyTenToTwelveFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlyTenToTwelveChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlyTwelveToFourteenFamily : TriplingAffineCofactorFamily :=
  ⟨54, 53, 2 ^ 28, 3 ^ 14, 2, 3 ^ 16, 2⟩

private theorem clock36EarlyTwelveToFourteenChecked :
    (⟨0, 0, [
    ⟨13504610314, 21, 2, 0, false, 0, 20, false⟩],
      (20, 0)⟩ : TriplingAffineCofactorChart).checked clock36EarlyTwelveToFourteenFamily = true := by decide

private theorem clock36EarlyTwelveToFourteenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 53) (hprice : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 14 * v) ↔ P (2 + 3 ^ 16 * v) := by
  simpa only [clock36EarlyTwelveToFourteenFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlyTwelveToFourteenChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlyToElevenFamily : TriplingAffineCofactorFamily :=
  ⟨1458, 863, 2 ^ 22, 3 ^ 11, 2, 3 ^ 13, 2⟩

private theorem clock36EarlyToElevenChecked :
    (⟨0, 0, [
    ⟨28957474818, 26, 0, 2, false, 0, 25, false⟩],
      (25, 0)⟩ : TriplingAffineCofactorChart).checked clock36EarlyToElevenFamily = true := by decide

private theorem clock36EarlyToElevenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 863) (hprice : 2 ^ 22 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 11 * v) ↔ P (2 + 3 ^ 13 * v) := by
  simpa only [clock36EarlyToElevenFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlyToElevenChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock36EarlyToSevenFamily : TriplingAffineCofactorFamily :=
  ⟨4374, 3779, 2 ^ 18, 3 ^ 10, 2, 3 ^ 9, 2⟩

private theorem clock36EarlyToSevenChecked :
    (⟨0, 0, [
    ⟨660428119, 20, 0, 0, true, 0, 19, false⟩],
      (19, 0)⟩ : TriplingAffineCofactorChart).checked clock36EarlyToSevenFamily = true := by decide

private theorem clock36EarlyToSevenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 3779) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 10 * v) ↔ P (2 + 3 ^ 9 * v) := by
  simpa only [clock36EarlyToSevenFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock36EarlyToSevenChecked hr
      (Nat.mod_one _).symm hprice hbelow

def triplingClockThirtySixEarlyShallowExponent (D : ℕ) : ℕ :=
  if D = 2 then 17 else if D = 3 then 16 else if D ≤ 5 then 14 else
    if D = 6 then 13 else if D ≤ 8 then 11 else if D = 9 then 10 else 9

def triplingClockThirtySixEarlyShallowPrice (D : ℕ) : ℕ :=
  if D = 2 then 2 ^ 30 else if D = 3 then 2 ^ 31 else if D ≤ 6 then 2 ^ 29 else 2 ^ 25

private theorem clock36EarlyLowResidue {d D u v r : ℕ}
    (hshape : 3 ^ D * u = 1 + 2 ^ 36 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hr : r < 2 * 3 ^ (D + 2)) (hrodd : Odd r)
    (hcop : Nat.Coprime (3 ^ (D + 2)) (2 ^ (d + 36))) (hcop₂ : Nat.Coprime 2 (3 ^ (D + 2)))
    (htest : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 36) * r) (3 ^ D)) :
    v % (2 * 3 ^ (D + 2)) = r := by
  let k := (2 ^ d * u) / 9
  have hu : 2 ^ d * u = 1 + 9 * k := by
    dsimp [k]
    rw [← hadm]
    exact (Nat.mod_add_div _ _).symm
  have hprod : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 36) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  have hm : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 36) * v) (3 ^ D) := by
    change (2 ^ d + 2 ^ (d + 36) * v) % (3 ^ (D + 2)) = 3 ^ D % (3 ^ (D + 2))
    rw [← hprod, hu, show 3 ^ D * (1 + 9 * k) = 3 ^ D + 3 ^ (D + 2) * k by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left]
  have hternary := (Nat.ModEq.add_left_cancel' (2 ^ d) (hm.trans htest.symm)).cancel_left_of_coprime hcop
  have hparity : Nat.ModEq 2 v r := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hrodd).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop₂).mp ⟨hparity, hternary⟩
  change v % (2 * 3 ^ (D + 2)) = r % (2 * 3 ^ (D + 2)) at hboth
  rwa [Nat.mod_eq_of_lt hr] at hboth

private theorem clock36EarlyThirdUpperSplit {v : ℕ} (hr : v % 486 = 269) :
    v % 972 = 269 ∨ v % 972 = 755 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 972)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 972)
  omega

private theorem clock36EarlyBudgetCheck : ∀ D : Fin 11, 2 ≤ D.val →
    3 ^ D.val * triplingClockThirtySixEarlyShallowPrice D.val ≤ 2 ^ (D.val - 3 + 36) := by decide

theorem triplingClockThirtySixEarlyShallowBudget {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 36 * v) :
    triplingClockThirtySixEarlyShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock36EarlyBudgetCheck ⟨D, by omega⟩ hlo
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D - 3 + 36 ≤ d + 36))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 36) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock36EarlyThirdNineSplit {v : ℕ} (hr : v % 486 = 161) :
    v % 1458 = 161 ∨ v % 1458 = 647 ∨ v % 1458 = 1133 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 1458)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 1458)
  omega

private theorem clock36EarlySecond {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 162 = 143) (hprice : 2 ^ 30 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + 3 ^ 17 * v) := by
  have h9 := clock36EarlySecondNineComparison hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 29 ≤ 2 ^ 30)).trans hprice) hbelow
  have hsize : triplingPositiveSmallPhaseBase v 7 ≤ 217 * v := by
    have hhelper : triplingPositiveSmallPhaseBase v 7 = 1 + 216 * v := by
      norm_num [triplingPositiveSmallPhaseBase] <;> ring
    rw [hhelper]
    have := hv.pos
    omega
  have hcap : 1048576 * triplingPositiveSmallPhaseBase v 7 < W b := by
    refine (Nat.mul_le_mul_left _ hsize).trans_lt ?_
    rw [← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right (by decide : 1048576 * 217 < 2 ^ 30) hv.pos).trans_le
      (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hwindow : P (9 * v) ↔ P (3 ^ 4 * v) := by
    simpa only [triplingMixedPhaseLabel, show 4 / 2 = 2 by decide, show 4 % 2 = 0 by decide,
      show 8 / 2 = 4 by decide, show 8 % 2 = 0 by decide, show (3 : ℕ) ^ 2 = 9 by decide, ite_true] using
      triplingPositive_smallPhaseCapWindow hp hW.2.1 (a := 4) (z := 8) hv
        (by decide) (by decide) hcap hbelow
  have h81 : Nat.ModEq 81 v 62 := by
    change v % 81 = 62
    rw [← Nat.mod_mod_of_dvd v (by decide : 81 ∣ 162), hr]
  have hunit : v % 3 = 2 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 162), hr]
  have hguards (i : ℕ) (hi : 4 ≤ i) (hhi : i < 10) :
      triplingPositiveFourBase i v % 243 ≠ 1 ∧ triplingPositiveFourBase i v % 243 ≠ 226 := by
    have hm : triplingPositiveFourBase i v % 243 = triplingPositiveFourBase i 62 % 243 := by
      change Nat.ModEq (3 * 81) (4 + 2 ^ (2 * i + 2) * (3 * v))
        (4 + 2 ^ (2 * i + 2) * (3 * 62))
      exact ((h81.mul_left' 3).mul_left (2 ^ (2 * i + 2))).add_left 4
    rw [hm]
    interval_cases i <;> decide
  have hfour := triplingPositive_pureWindowFromFour hp hW (a := 4) (z := 10)
    (by decide) (by decide) hv hunit hguards
    ((Nat.mul_le_mul_right v (by decide : triplingPositiveFourWindowPrice 10 ≤ 2 ^ 30)).trans hprice)
    hbelow
  exact h9.trans (hwindow.trans (hfour.trans (clock36EarlySecondHighComparison hp hW hr hprice hbelow)))

private theorem clock36EarlyThirdLower {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 161) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + 3 ^ 7 * v) := by
  have h9 : P v ↔ P (9 * v) := by
    rcases clock36EarlyThirdNineSplit hr with h1 | h2 | h3
    · exact clock36EarlyThirdNineAComparison hp hW h1 hprice hbelow
    · exact clock36EarlyThirdNineBComparison hp hW h2 hprice hbelow
    · exact clock36EarlyThirdNineCComparison hp hW h3 hprice hbelow
  exact h9.trans (clock36EarlyThirdLowerComparison hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 13 ≤ 2 ^ 29)).trans hprice) hbelow)

private theorem clock36EarlyFromSeven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 53) (hprice : 2 ^ 22 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 9 * v) ↔ P (2 + 3 ^ 11 * v) := by
  have h8 := clock36EarlySevenToEightComparison hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 20 ≤ 2 ^ 22)).trans hprice) hbelow
  exact h8.trans (clock36EarlyEightToNineComparison hp hW hr hprice hbelow)

private theorem clock36EarlyFromNine {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 53) (hprice : 2 ^ 25 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 11 * v) ↔ P (2 + 3 ^ 14 * v) := by
  have h10 := clock36EarlyNineToTenComparison hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 24 ≤ 2 ^ 25)).trans hprice) hbelow
  exact h10.trans (clock36EarlyTenToTwelveComparison hp hW hr hprice hbelow)

theorem triplingClockThirtySixEarlyShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 36 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockThirtySixEarlyShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + 3 ^ triplingClockThirtySixEarlyShallowExponent D * v) := by
  by_cases h2 : D = 2
  · subst D
    have hd : d = 0 := by omega
    subst d
    have hr : v % 162 = 143 := clock36EarlyLowResidue (r := 143) hshape hadm hv
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact clock36EarlySecond hp hW hv hr hprice hbelow
  have hr54 : v % 54 = 53 :=
    triplingUpperCofactorResidue (m := 3) (r := 53) (by omega) (by decide) hshape hv (by decide)
  by_cases h3 : D = 3
  · subst D
    have hraw : 2 ^ 31 * v ≤ b := hprice
    have hprefix : P v ↔ P (2 + 3 ^ 7 * v) := by
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      · have hr : v % 486 = 161 := clock36EarlyLowResidue (r := 161) hshape hadm hv
          (by decide) (by decide) (by decide) (by decide) (by decide)
        exact clock36EarlyThirdLower hp hW hr
          ((Nat.mul_le_mul_right v (by decide : 2 ^ 29 ≤ 2 ^ 31)).trans hraw) hbelow
      · have hr : v % 486 = 269 := clock36EarlyLowResidue (r := 269) hshape hadm hv
          (by decide) (by decide) (by decide) (by decide) (by decide)
        rcases clock36EarlyThirdUpperSplit hr with he | he
        · exact clock36EarlyThirdUpperEvenComparison hp hW he hraw hbelow
        · exact clock36EarlyThirdUpperOddComparison hp hW he hraw hbelow
    have h7 := triplingPositive_mixedFiveToSevenOfResidue53WithFullCap hp hW hr54
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 30 ≤ 2 ^ 31)).trans hraw) hbelow
    have h9 := clock36EarlyFromSeven hp hW hr54
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 22 ≤ 2 ^ 31)).trans hraw) hbelow
    have h12 := clock36EarlyFromNine hp hW hr54
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 25 ≤ 2 ^ 31)).trans hraw) hbelow
    have h14 := clock36EarlyTwelveToFourteenComparison hp hW hr54
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 28 ≤ 2 ^ 31)).trans hraw) hbelow
    exact hprefix.trans (h7.trans (h9.trans (h12.trans h14)))
  by_cases hlow : D ≤ 6
  · have hr : v % 162 = 53 :=
      triplingUpperCofactorResidue (m := 4) (r := 53) (by omega) (by decide) hshape hv (by decide)
    have hraw : 2 ^ 29 * v ≤ b := by
      simpa only [triplingClockThirtySixEarlyShallowPrice, ite_eq_right h2,
        ite_eq_right h3, ite_eq_left hlow] using hprice
    have hfirst := clock36EarlyFourthComparison hp hW hr hraw hbelow
    have h7 := triplingPositive_mixedFiveToSevenOfResidue53 hp hW hr
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 19 ≤ 2 ^ 29)).trans hraw) hbelow
    have h9 := hfirst.trans (h7.trans (clock36EarlyFromSeven hp hW hr54
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 22 ≤ 2 ^ 29)).trans hraw) hbelow))
    by_cases h6 : D = 6
    · subst D
      have hm : v % 1458 = 863 :=
        triplingUpperCofactorResidue (m := 6) (r := 863) (by decide) (by decide) hshape hv (by decide)
      exact h9.trans (clock36EarlyToElevenComparison hp hW hm
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 22 ≤ 2 ^ 29)).trans hraw) hbelow)
    have h12 := h9.trans (clock36EarlyFromNine hp hW hr54
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 25 ≤ 2 ^ 29)).trans hraw) hbelow)
    rcases (show D = 4 ∨ D = 5 by omega) with rfl | rfl <;> exact h12
  have hr : v % 4374 = 3779 :=
    triplingUpperCofactorResidue (m := 7) (r := 3779) (by omega) (by decide) hshape hv (by decide)
  have hraw : 2 ^ 25 * v ≤ b := by
    simpa only [triplingClockThirtySixEarlyShallowPrice, ite_eq_right h2,
      ite_eq_right h3, ite_eq_right hlow] using hprice
  have h8 := clock36EarlySeventhComparison hp hW hr hraw hbelow
  have h9 := h8.trans (clock36EarlyEightToNineComparison hp hW hr54
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 22 ≤ 2 ^ 25)).trans hraw) hbelow)
  rcases (show D = 7 ∨ D = 8 ∨ D = 9 ∨ D = 10 by omega) with rfl | rfl | rfl | rfl
  · exact h9
  · exact h9
  · exact h8
  · exact h8.trans (clock36EarlyToSevenComparison hp hW hr
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 18 ≤ 2 ^ 25)).trans hraw) hbelow)

private theorem clock36EarlyReference : ∀ D : Fin 11, 2 ≤ D.val →
    TriplingScaledClockReplay D.val 36 0 (triplingClockThirtySixEarlyShallowExponent D.val) 2 1 := by decide

theorem triplingClockThirtySixEarlyShallowLanding {D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hshape : 3 ^ D * u = 1 + 2 ^ 36 * v) :
    shortcutStep^[36] u = 2 + 3 ^ triplingClockThirtySixEarlyShallowExponent D * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (36 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hland, hodds⟩ := clock36EarlyReference ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (Nat.zero_le D) hx hland hodds

private theorem clock36EarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem triplingAgreement_of_clockThirtySixEarlyShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 36 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hshape
    omega
  have hleft := (clock36EarlyLabel hp (shortcutFork_halvings d u)).trans
    (clock36EarlyLabel hp (triplingClockThirtySixEarlyShallowLanding hlo hhi hshape))
  have hcmp := triplingClockThirtySixEarlyShallowComparison hp hW hlo hhi hphase hshape hv hadm
    (triplingClockThirtySixEarlyShallowBudget hlo hhi hphase hshape) hbelow
  exact hleft.trans (hcmp.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 36) hphase hshape).symm)

#print axioms triplingPositive_mixedFiveToSevenOfResidue53
#print axioms triplingPositive_mixedFiveToSevenOfResidue53WithFullCap
#print axioms triplingClockThirtySixEarlyShallowBudget
#print axioms triplingClockThirtySixEarlyShallowComparison
#print axioms triplingClockThirtySixEarlyShallowLanding
#print axioms triplingAgreement_of_clockThirtySixEarlyShallow

end CollatzConjecture
