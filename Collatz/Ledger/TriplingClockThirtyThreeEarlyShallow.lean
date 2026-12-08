import Collatz.Ledger.TriplingClockThirtyFiveEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 700

private def clock33EarlySecond253Family : TriplingAffineCofactorFamily :=
  ⟨486, 253, 2 ^ 29, 1, 0, 3 ^ 6, 0⟩

private theorem clock33EarlySecond253Checked :
    (⟨0, 0, [
    ⟨198967296, 19, 0, 1, false, 0, 18, false⟩,
    ⟨25467813801, 26, 0, 3, false, 0, 7, false⟩,
    ⟨50935627476, 27, 0, 2, false, 8, 9, false⟩,
    ⟨1591737750, 22, 0, 3, false, 24, 19, false⟩,
    ⟨6217722, 14, 0, 4, true, 14, 6, true⟩,
    ⟨1554498, 12, 0, 3, false, 7, 5, true⟩,
    ⟨3108969, 13, 0, 3, false, 3, 4, false⟩,
    ⟨388614, 10, 0, 1, false, 9, 6, false⟩,
    ⟨3108870, 13, 0, 2, false, 8, 11, false⟩,
    ⟨6217731, 14, 0, 2, false, 3, 4, false⟩],
      (14, 1)⟩ : TriplingAffineCofactorChart).checked clock33EarlySecond253Family = true := by decide

private theorem clock33EarlySecond253Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 253) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock33EarlySecond253Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock33EarlySecond253Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock33EarlySecond415Family : TriplingAffineCofactorFamily :=
  ⟨486, 415, 2 ^ 28, 1, 0, 3 ^ 6, 0⟩

private theorem clock33EarlySecond415Checked :
    (⟨0, 0, [
    ⟨79680, 7, 0, 1, false, 0, 6, false⟩,
    ⟨10198962, 14, 0, 2, false, 0, 7, false⟩,
    ⟨5099436, 13, 0, 4, true, 11, 10, true⟩,
    ⟨2549826, 12, 0, 3, false, 6, 5, false⟩,
    ⟨29881, 4, 1, 0, false, 8, 0, true⟩,
    ⟨637446, 10, 0, 1, false, 2, 8, false⟩,
    ⟨81592380, 17, 0, 3, false, 8, 15, false⟩],
      (17, 1)⟩ : TriplingAffineCofactorChart).checked clock33EarlySecond415Family = true := by decide

private theorem clock33EarlySecond415Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 415) (hprice : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock33EarlySecond415Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock33EarlySecond415Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock33EarlySecond91Family : TriplingAffineCofactorFamily :=
  ⟨1458, 91, 2 ^ 26, 1, 0, 3 ^ 6, 0⟩

private theorem clock33EarlySecond91Checked :
    (⟨0, 0, [
    ⟨23855104, 19, 0, 0, false, 0, 18, false⟩,
    ⟨97710505848, 31, 0, 3, true, 3, 15, false⟩,
    ⟨763363368, 24, 0, 2, true, 29, 22, false⟩,
    ⟨2981890, 16, 0, 0, true, 16, 8, false⟩],
      (16, 1)⟩ : TriplingAffineCofactorChart).checked clock33EarlySecond91Family = true := by decide

private theorem clock33EarlySecond91Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 91) (hprice : 2 ^ 26 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock33EarlySecond91Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock33EarlySecond91Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock33EarlySecond577Family : TriplingAffineCofactorFamily :=
  ⟨1458, 577, 2 ^ 14, 1, 0, 3 ^ 6, 0⟩

private theorem clock33EarlySecond577Checked :
    (⟨0, 0, [
    ⟨2363392, 13, 0, 0, false, 0, 12, false⟩,
    ⟨151257078, 19, 0, 3, true, 0, 6, false⟩,
    ⟨2363394, 13, 0, 1, true, 9, 3, false⟩,
    ⟨37814292, 17, 0, 2, false, 0, 4, false⟩],
      (17, 1)⟩ : TriplingAffineCofactorChart).checked clock33EarlySecond577Family = true := by decide

private theorem clock33EarlySecond577Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 577) (hprice : 2 ^ 14 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock33EarlySecond577Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock33EarlySecond577Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock33EarlySecond1063Family : TriplingAffineCofactorFamily :=
  ⟨1458, 1063, 2 ^ 29, 1, 0, 3 ^ 6, 0⟩

private theorem clock33EarlySecond1063Checked :
    (⟨0, 0, [
    ⟨1063, 1, 0, 0, false, 0, 0, true⟩,
    ⟨4353273, 13, 0, 2, false, 0, 12, true⟩,
    ⟨544159, 10, 0, 0, false, 3, 0, false⟩,
    ⟨8706528, 14, 0, 4, true, 9, 13, true⟩,
    ⟨272136, 9, 0, 1, false, 8, 3, false⟩,
    ⟨28702, 1, 3, 0, true, 8, 0, true⟩,
    ⟨38269, 3, 2, 0, false, 0, 2, true⟩,
    ⟨76537, 4, 2, 0, false, 2, 3, true⟩,
    ⟨114805, 3, 3, 0, false, 2, 1, true⟩,
    ⟨229609, 4, 3, 0, false, 2, 3, true⟩,
    ⟨4354050, 13, 0, 1, false, 2, 11, false⟩,
    ⟨34832422, 16, 0, 0, false, 11, 14, false⟩,
    ⟨6531076, 12, 1, 0, false, 9, 5, false⟩,
    ⟨278659173, 19, 0, 1, true, 9, 16, false⟩],
      (19, 1)⟩ : TriplingAffineCofactorChart).checked clock33EarlySecond1063Family = true := by decide

private theorem clock33EarlySecond1063Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 1063) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock33EarlySecond1063Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock33EarlySecond1063Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock33EarlyThirdLowerNineFamily : TriplingAffineCofactorFamily :=
  ⟨486, 73, 2 ^ 28, 1, 0, 9, 0⟩

private theorem clock33EarlyThirdLowerNineChecked :
    (⟨0, 0, [
    ⟨111618, 10, 0, 4, false, 0, 9, true⟩,
    ⟨109, 0, 0, 0, false, 10, 0, true⟩,
    ⟨13932, 7, 0, 4, true, 0, 7, true⟩,
    ⟨224613, 11, 0, 4, false, 3, 7, true⟩,
    ⟨449145, 12, 0, 4, false, 2, 3, true⟩,
    ⟨224559, 11, 0, 3, false, 2, 1, true⟩,
    ⟨449091, 12, 0, 3, false, 2, 3, true⟩,
    ⟨14022, 7, 0, 2, false, 10, 5, false⟩],
      (7, 1)⟩ : TriplingAffineCofactorChart).checked clock33EarlyThirdLowerNineFamily = true := by decide

private theorem clock33EarlyThirdLowerNineComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 73) (hprice : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (9 * v) := by
  simpa only [clock33EarlyThirdLowerNineFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock33EarlyThirdLowerNineChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock33EarlyThirdLowerEnd73Family : TriplingAffineCofactorFamily :=
  ⟨1458, 73, 2 ^ 17, 3 ^ 4, 0, 3 ^ 6, 0⟩

private theorem clock33EarlyThirdLowerEnd73Checked :
    (⟨0, 0, [
    ⟨153092700, 22, 0, 3, false, 1, 22, false⟩,
    ⟨19136583, 19, 0, 2, true, 11, 8, false⟩],
      (19, 1)⟩ : TriplingAffineCofactorChart).checked clock33EarlyThirdLowerEnd73Family = true := by decide

private theorem clock33EarlyThirdLowerEnd73Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 73) (hprice : 2 ^ 17 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 4 * v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock33EarlyThirdLowerEnd73Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock33EarlyThirdLowerEnd73Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock33EarlyThirdLowerEnd559Family : TriplingAffineCofactorFamily :=
  ⟨1458, 559, 2 ^ 15, 3 ^ 4, 0, 3 ^ 6, 0⟩

private theorem clock33EarlyThirdLowerEnd559Checked :
    (⟨0, 0, [
    ⟨4579338, 14, 0, 1, false, 1, 14, false⟩,
    ⟨9158662, 15, 0, 0, false, 12, 13, false⟩,
    ⟨146538567, 19, 0, 2, true, 8, 12, false⟩],
      (19, 1)⟩ : TriplingAffineCofactorChart).checked clock33EarlyThirdLowerEnd559Family = true := by decide

private theorem clock33EarlyThirdLowerEnd559Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 559) (hprice : 2 ^ 15 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 4 * v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock33EarlyThirdLowerEnd559Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock33EarlyThirdLowerEnd559Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock33EarlyThirdLowerEnd1045Family : TriplingAffineCofactorFamily :=
  ⟨1458, 1045, 2 ^ 16, 3 ^ 4, 0, 3 ^ 6, 0⟩

private theorem clock33EarlyThirdLowerEnd1045Checked :
    (⟨0, 0, [
    ⟨273940488, 19, 0, 3, false, 1, 19, false⟩,
    ⟨34242562, 16, 0, 0, true, 11, 8, false⟩],
      (16, 1)⟩ : TriplingAffineCofactorChart).checked clock33EarlyThirdLowerEnd1045Family = true := by decide

private theorem clock33EarlyThirdLowerEnd1045Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 1045) (hprice : 2 ^ 16 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 4 * v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock33EarlyThirdLowerEnd1045Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock33EarlyThirdLowerEnd1045Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock33EarlyThirdUpper451Family : TriplingAffineCofactorFamily :=
  ⟨972, 451, 2 ^ 29, 1, 0, 3 ^ 4, 0⟩

private theorem clock33EarlyThirdUpper451Checked :
    (⟨0, 0, [
    ⟨11349786204, 25, 0, 3, false, 0, 23, false⟩,
    ⟨2837446290, 23, 0, 2, false, 15, 13, false⟩,
    ⟨5541885, 14, 0, 3, true, 23, 14, true⟩],
      (13, 1)⟩ : TriplingAffineCofactorChart).checked clock33EarlyThirdUpper451Family = true := by decide

private theorem clock33EarlyThirdUpper451Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 451) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 4 * v) := by
  simpa only [clock33EarlyThirdUpper451Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock33EarlyThirdUpper451Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock33EarlyThirdUpper937Family : TriplingAffineCofactorFamily :=
  ⟨972, 937, 2 ^ 28, 1, 0, 3 ^ 4, 0⟩

private theorem clock33EarlyThirdUpper937Checked :
    (⟨0, 0, [
    ⟨719613, 10, 0, 2, false, 0, 8, true⟩,
    ⟨1439217, 11, 0, 2, false, 2, 3, true⟩,
    ⟨719604, 10, 0, 4, true, 11, 10, true⟩,
    ⟨44982, 6, 0, 3, false, 4, 0, false⟩,
    ⟨179910, 8, 0, 2, false, 0, 2, true⟩,
    ⟨5756940, 13, 0, 3, false, 3, 8, true⟩],
      (12, 1)⟩ : TriplingAffineCofactorChart).checked clock33EarlyThirdUpper937Family = true := by decide

private theorem clock33EarlyThirdUpper937Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 937) (hprice : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 4 * v) := by
  simpa only [clock33EarlyThirdUpper937Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock33EarlyThirdUpper937Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock33EarlyThirdUpperEndFamily : TriplingAffineCofactorFamily :=
  ⟨486, 451, 2 ^ 17, 3 ^ 4, 0, 3 ^ 6, 0⟩

private theorem clock33EarlyThirdUpperEndChecked :
    (⟨0, 0, [
    ⟨11083806, 14, 0, 2, false, 1, 14, false⟩,
    ⟨44335116, 16, 0, 2, false, 12, 14, false⟩,
    ⟨33251347, 14, 1, 0, false, 15, 13, false⟩],
      (14, 1)⟩ : TriplingAffineCofactorChart).checked clock33EarlyThirdUpperEndFamily = true := by decide

private theorem clock33EarlyThirdUpperEndComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 451) (hprice : 2 ^ 17 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 4 * v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock33EarlyThirdUpperEndFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock33EarlyThirdUpperEndChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock33EarlyFourthFamily : TriplingAffineCofactorFamily :=
  ⟨162, 19, 2 ^ 26, 1, 0, 3 ^ 4, 0⟩

private theorem clock33EarlyFourthChecked :
    (⟨0, 0, [
    ⟨87561, 10, 0, 4, true, 0, 9, true⟩,
    ⟨21897, 8, 0, 3, false, 2, 0, true⟩,
    ⟨87570, 10, 0, 2, false, 0, 2, false⟩],
      (10, 1)⟩ : TriplingAffineCofactorChart).checked clock33EarlyFourthFamily = true := by decide

private theorem clock33EarlyFourthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 19) (hprice : 2 ^ 26 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 4 * v) := by
  simpa only [clock33EarlyFourthFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock33EarlyFourthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock33EarlyFourthEndFamily : TriplingAffineCofactorFamily :=
  ⟨162, 19, 2 ^ 17, 3 ^ 4, 0, 3 ^ 6, 0⟩

private theorem clock33EarlyFourthEndChecked :
    (⟨0, 0, [
    ⟨1400922, 14, 0, 3, false, 1, 14, false⟩,
    ⟨2801718, 15, 0, 2, false, 12, 13, false⟩,
    ⟨1400844, 14, 0, 1, false, 8, 7, false⟩,
    ⟨1400851, 14, 0, 0, false, 13, 13, false⟩],
      (14, 1)⟩ : TriplingAffineCofactorChart).checked clock33EarlyFourthEndFamily = true := by decide

private theorem clock33EarlyFourthEndComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 19) (hprice : 2 ^ 17 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 4 * v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock33EarlyFourthEndFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock33EarlyFourthEndChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock33EarlySeventhFamily : TriplingAffineCofactorFamily :=
  ⟨4374, 1801, 2 ^ 17, 1, 0, 3 ^ 6, 0⟩

private theorem clock33EarlySeventhChecked :
    (⟨0, 0, [
    ⟨115264, 7, 1, 0, false, 0, 6, false⟩,
    ⟨4917924, 14, 0, 2, true, 0, 7, false⟩,
    ⟨1258991532, 22, 0, 3, false, 3, 11, false⟩,
    ⟨11065348, 12, 2, 0, false, 19, 9, false⟩,
    ⟨157373794, 19, 0, 0, false, 9, 16, false⟩],
      (19, 1)⟩ : TriplingAffineCofactorChart).checked clock33EarlySeventhFamily = true := by decide

private theorem clock33EarlySeventhComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 1801) (hprice : 2 ^ 17 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock33EarlySeventhFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock33EarlySeventhChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock33EarlySixToSevenFamily : TriplingAffineCofactorFamily :=
  ⟨18, 1, 2 ^ 18, 3 ^ 6, 0, 3 ^ 7, 0⟩

private theorem clock33EarlySixToSevenChecked :
    (⟨0, 0, [
    ⟨663723, 14, 0, 2, true, 1, 14, false⟩,
    ⟨1327275, 15, 0, 2, true, 13, 14, false⟩],
      (15, 1)⟩ : TriplingAffineCofactorChart).checked clock33EarlySixToSevenFamily = true := by decide

private theorem clock33EarlySixToSevenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 18 = 1) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 6 * v) ↔ P (3 ^ 7 * v) := by
  simpa only [clock33EarlySixToSevenFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock33EarlySixToSevenChecked hr
      (Nat.mod_one _).symm hprice hbelow

private theorem clock33EarlyLowResidue {d D u v r : ℕ}
    (hshape : 3 ^ D * u = 1 + 2 ^ 33 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hr : r < 2 * 3 ^ (D + 2)) (hrodd : Odd r)
    (hcop : Nat.Coprime (3 ^ (D + 2)) (2 ^ (d + 33))) (hcop₂ : Nat.Coprime 2 (3 ^ (D + 2)))
    (htest : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 33) * r) (3 ^ D)) :
    v % (2 * 3 ^ (D + 2)) = r := by
  let k := (2 ^ d * u) / 9
  have hu : 2 ^ d * u = 1 + 9 * k := by
    dsimp [k]
    rw [← hadm]
    exact (Nat.mod_add_div _ _).symm
  have hprod : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 33) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  have hm : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 33) * v) (3 ^ D) := by
    change (2 ^ d + 2 ^ (d + 33) * v) % (3 ^ (D + 2)) = 3 ^ D % (3 ^ (D + 2))
    rw [← hprod, hu, show 3 ^ D * (1 + 9 * k) = 3 ^ D + 3 ^ (D + 2) * k by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left]
  have hternary := (Nat.ModEq.add_left_cancel' (2 ^ d) (hm.trans htest.symm)).cancel_left_of_coprime hcop
  have hparity : Nat.ModEq 2 v r := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hrodd).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop₂).mp ⟨hparity, hternary⟩
  change v % (2 * 3 ^ (D + 2)) = r % (2 * 3 ^ (D + 2)) at hboth
  rwa [Nat.mod_eq_of_lt hr] at hboth

private theorem clock33EarlySecondSplit {v : ℕ} (hr : v % 162 = 91) :
    v % 486 = 91 ∨ v % 486 = 253 ∨ v % 486 = 415 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 162 ∣ 486)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 486)
  omega

private theorem clock33EarlySecond91Split {v : ℕ} (hr : v % 486 = 91) :
    v % 1458 = 91 ∨ v % 1458 = 577 ∨ v % 1458 = 1063 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 1458)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 1458)
  omega

private theorem clock33EarlyThirdLowerSplit {v : ℕ} (hr : v % 486 = 73) :
    v % 1458 = 73 ∨ v % 1458 = 559 ∨ v % 1458 = 1045 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 1458)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 1458)
  omega

private theorem clock33EarlyThirdUpperSplit {v : ℕ} (hr : v % 486 = 451) :
    v % 972 = 451 ∨ v % 972 = 937 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 972)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 972)
  omega

def triplingClockThirtyThreeEarlyShallowExponent (D : ℕ) : ℕ :=
  if D = 2 then 15 else if D = 3 then 14 else if D ≤ 5 then 12 else
    if D = 6 then 11 else if D ≤ 8 then 9 else if D = 9 then 8 else 7

def triplingClockThirtyThreeEarlyShallowPrice (d D : ℕ) : ℕ :=
  if D = 2 then 2 ^ 29 else if D = 3 then (if d = 0 then 2 ^ 28 else 2 ^ 29) else
    if D ≤ 6 then 2 ^ 26 else 2 ^ 19

private theorem clock33EarlyBudgetCheck : ∀ D : Fin 11, ∀ d : Fin 9, 2 ≤ D.val →
    (D.val = d.val + 2 ∨ D.val = d.val + 3) →
    3 ^ D.val * triplingClockThirtyThreeEarlyShallowPrice d.val D.val ≤ 2 ^ (d.val + 33) := by decide

theorem triplingClockThirtyThreeEarlyShallowBudget {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 33 * v) :
    triplingClockThirtyThreeEarlyShallowPrice d D * v ≤ 2 ^ d * u := by
  have hcoef := clock33EarlyBudgetCheck ⟨D, by omega⟩ ⟨d, by omega⟩ hlo hphase
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 33) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock33EarlySecondPrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 91) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ 6 * v) := by
  rcases clock33EarlySecondSplit hr with hs | hs | hs
  · rcases clock33EarlySecond91Split hs with ht | ht | ht
    · exact clock33EarlySecond91Comparison hp hW ht
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 26 ≤ 2 ^ 29)).trans hprice) hbelow
    · exact clock33EarlySecond577Comparison hp hW ht
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 14 ≤ 2 ^ 29)).trans hprice) hbelow
    · exact clock33EarlySecond1063Comparison hp hW ht hprice hbelow
  · exact clock33EarlySecond253Comparison hp hW hs hprice hbelow
  · exact clock33EarlySecond415Comparison hp hW hs
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 28 ≤ 2 ^ 29)).trans hprice) hbelow

private theorem clock33EarlyThirdLowPrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 486 = 73) (hprice : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ 6 * v) := by
  have hsize : triplingPositiveSmallPhaseBase v 7 ≤ triplingPositiveSmallPhaseBase 1 7 * v := by
    unfold triplingPositiveSmallPhaseBase
    rw [mul_one, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add hv.pos le_rfl
  have hcap : 1048576 * triplingPositiveSmallPhaseBase v 7 < W b := by
    refine (Nat.mul_le_mul_left _ hsize).trans_lt ?_
    rw [← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right
      (by decide : 1048576 * triplingPositiveSmallPhaseBase 1 7 < 2 ^ 28) hv.pos).trans_le
      (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have h4 : P (9 * v) ↔ P (3 ^ 4 * v) :=
    triplingPositive_smallPhaseCapWindow hp hW.2.1 (a := 4) (z := 8) hv (by decide) (by decide) hcap hbelow
  have hprefix := (clock33EarlyThirdLowerNineComparison hp hW hr hprice hbelow).trans h4
  have hfinish : P (3 ^ 4 * v) ↔ P (3 ^ 6 * v) := by
    rcases clock33EarlyThirdLowerSplit hr with hs | hs | hs
    · exact clock33EarlyThirdLowerEnd73Comparison hp hW hs
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 17 ≤ 2 ^ 28)).trans hprice) hbelow
    · exact clock33EarlyThirdLowerEnd559Comparison hp hW hs
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 15 ≤ 2 ^ 28)).trans hprice) hbelow
    · exact clock33EarlyThirdLowerEnd1045Comparison hp hW hs
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 16 ≤ 2 ^ 28)).trans hprice) hbelow
  exact hprefix.trans hfinish

private theorem clock33EarlyThirdHighPrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 451) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ 6 * v) := by
  have h4 : P v ↔ P (3 ^ 4 * v) := by
    rcases clock33EarlyThirdUpperSplit hr with hs | hs
    · exact clock33EarlyThirdUpper451Comparison hp hW hs hprice hbelow
    · exact clock33EarlyThirdUpper937Comparison hp hW hs
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 28 ≤ 2 ^ 29)).trans hprice) hbelow
  exact h4.trans (clock33EarlyThirdUpperEndComparison hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 17 ≤ 2 ^ 29)).trans hprice) hbelow)

private theorem clock33EarlyFinish {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v z : ℕ} (hv : Odd v) (hr : v % 18 = 1) (hz : 7 ≤ z)
    (hsmall : 2 ^ 18 * v ≤ b) (hprice : triplingPositiveNineteenWindowPrice z * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ 6 * v) ↔ P (3 ^ z * v) := by
  have h9 : v % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 18), hr]
  have hguard : 8 ≤ 7 ∨ (v % 9 ≠ 2 ∧ v % 9 ≠ 4) := by rw [h9]; decide
  exact (clock33EarlySixToSevenComparison hp hW hr hsmall hbelow).trans
    (triplingPositive_pureWindowFromNineteen hp hW hv (by decide) hz hguard hprice hbelow)

private theorem clock33EarlyPure {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 33 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockThirtyThreeEarlyShallowPrice d D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (3 ^ (triplingClockThirtyThreeEarlyShallowExponent D - 1) * v) := by
  have h18 : v % 18 = 1 :=
    triplingUpperCofactorResidue (m := 2) (r := 1) hlo (by decide) hshape hv (by decide)
  have finish (z B : ℕ) (hz : 7 ≤ z) (hsmall : 2 ^ 18 ≤ B)
      (hcoef : triplingPositiveNineteenWindowPrice z ≤ B) (hr : B * v ≤ b)
      (hin : P v ↔ P (3 ^ 6 * v)) : P v ↔ P (3 ^ z * v) :=
    hin.trans (clock33EarlyFinish hp hW hv h18 hz
      ((Nat.mul_le_mul_right v hsmall).trans hr) ((Nat.mul_le_mul_right v hcoef).trans hr) hbelow)
  by_cases h2 : D = 2
  · subst D
    have hd : d = 0 := by omega
    subst d
    have hr : v % 162 = 91 := clock33EarlyLowResidue (r := 91) hshape hadm hv
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact finish 14 (2 ^ 29) (by decide) (by decide) (by decide) hprice
      (clock33EarlySecondPrefix hp hW hr hprice hbelow)
  by_cases h3 : D = 3
  · subst D
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · have hr : v % 486 = 73 := clock33EarlyLowResidue (r := 73) hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      exact finish 13 (2 ^ 28) (by decide) (by decide) (by decide) hprice
        (clock33EarlyThirdLowPrefix hp hW hv hr hprice hbelow)
    · have hr : v % 486 = 451 := clock33EarlyLowResidue (r := 451) hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      exact finish 13 (2 ^ 29) (by decide) (by decide) (by decide) hprice
        (clock33EarlyThirdHighPrefix hp hW hr hprice hbelow)
  by_cases h6 : D ≤ 6
  · have hr : v % 162 = 19 :=
      triplingUpperCofactorResidue (m := 4) (r := 19) (by omega) (by decide) hshape hv (by decide)
    have hrank : 2 ^ 26 * v ≤ b := by
      simpa only [triplingClockThirtyThreeEarlyShallowPrice, ite_eq_right h2,
        ite_eq_right h3, ite_eq_left h6] using hprice
    have h4 := clock33EarlyFourthComparison hp hW hr hrank hbelow
    have hin := h4.trans (clock33EarlyFourthEndComparison hp hW hr
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 17 ≤ 2 ^ 26)).trans hrank) hbelow)
    rcases (show D = 4 ∨ D = 5 ∨ D = 6 by omega) with rfl | rfl | rfl
    · exact finish 11 (2 ^ 26) (by decide) (by decide) (by decide) hrank hin
    · exact finish 11 (2 ^ 26) (by decide) (by decide) (by decide) hrank hin
    · exact finish 10 (2 ^ 26) (by decide) (by decide) (by decide) hrank hin
  have hr : v % 4374 = 1801 :=
    triplingUpperCofactorResidue (m := 7) (r := 1801) (by omega) (by decide) hshape hv (by decide)
  have hrank : 2 ^ 19 * v ≤ b := by
    simpa only [triplingClockThirtyThreeEarlyShallowPrice, ite_eq_right h2,
      ite_eq_right h3, ite_eq_right h6] using hprice
  have hin := clock33EarlySeventhComparison hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 17 ≤ 2 ^ 19)).trans hrank) hbelow
  rcases (show D = 7 ∨ D = 8 ∨ D = 9 ∨ D = 10 by omega) with rfl | rfl | rfl | rfl
  · exact finish 8 (2 ^ 19) (by decide) (by decide) (by decide) hrank hin
  · exact finish 8 (2 ^ 19) (by decide) (by decide) (by decide) hrank hin
  · exact finish 7 (2 ^ 19) (by decide) (by decide) (by decide) hrank hin
  · exact hin

theorem triplingClockThirtyThreeEarlyShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 33 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockThirtyThreeEarlyShallowPrice d D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (1 + 3 ^ triplingClockThirtyThreeEarlyShallowExponent D * v) := by
  let E := triplingClockThirtyThreeEarlyShallowExponent D
  have he : 1 ≤ E := by
    dsimp [E, triplingClockThirtyThreeEarlyShallowExponent]
    split_ifs <;> decide
  have h := triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)
  have hterminal : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
    simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using h
  exact (clock33EarlyPure hp hW hlo hhi hphase hshape hv hadm hprice hbelow).trans hterminal.symm

private theorem clock33EarlyReference : ∀ D : Fin 11, 2 ≤ D.val →
    TriplingScaledClockReplay D.val 33 0 (triplingClockThirtyThreeEarlyShallowExponent D.val) 1 1 := by decide

theorem triplingClockThirtyThreeEarlyShallowLanding {D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hshape : 3 ^ D * u = 1 + 2 ^ 33 * v) :
    shortcutStep^[33] u = 1 + 3 ^ triplingClockThirtyThreeEarlyShallowExponent D * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (33 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hland, hodds⟩ := clock33EarlyReference ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (Nat.zero_le D) hx hland hodds

private theorem clock33EarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem triplingAgreement_of_clockThirtyThreeEarlyShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 33 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hshape
    omega
  have hleft := (clock33EarlyLabel hp (shortcutFork_halvings d u)).trans
    (clock33EarlyLabel hp (triplingClockThirtyThreeEarlyShallowLanding hlo hhi hshape))
  have hcmp := triplingClockThirtyThreeEarlyShallowComparison hp hW hlo hhi hphase hshape hv hadm
    (triplingClockThirtyThreeEarlyShallowBudget hlo hhi hphase hshape) hbelow
  exact hleft.trans (hcmp.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 33) hphase hshape).symm)

#print axioms triplingClockThirtyThreeEarlyShallowBudget
#print axioms triplingClockThirtyThreeEarlyShallowComparison
#print axioms triplingClockThirtyThreeEarlyShallowLanding
#print axioms triplingAgreement_of_clockThirtyThreeEarlyShallow

end CollatzConjecture
