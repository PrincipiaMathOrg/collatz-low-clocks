import Collatz.Ledger.TriplingClockThirtyFiveEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 700

private def clock31EarlySecond121Family : TriplingAffineCofactorFamily :=
  ⟨1458, 121, 2 ^ 12, 1, 0, 3 ^ 5, 0⟩

private theorem clock31EarlySecond121Checked :
    (⟨0, 0, [
    ⟨123904, 11, 0, 0, false, 0, 10, false⟩,
    ⟨7929846, 17, 0, 3, true, 0, 6, false⟩,
    ⟨123906, 11, 0, 1, true, 9, 3, false⟩,
    ⟨1982484, 15, 0, 2, false, 0, 4, false⟩],
      (15, 1)⟩ : TriplingAffineCofactorChart).checked clock31EarlySecond121Family = true := by decide

private theorem clock31EarlySecond121Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 121) (hprice : 2 ^ 12 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 5 * v) := by
  simpa only [clock31EarlySecond121Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock31EarlySecond121Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock31EarlySecond607Family : TriplingAffineCofactorFamily :=
  ⟨1458, 607, 2 ^ 27, 1, 0, 3 ^ 5, 0⟩

private theorem clock31EarlySecond607Checked :
    (⟨0, 0, [
    ⟨9712, 5, 0, 0, false, 0, 4, false⟩,
    ⟨1243110, 12, 0, 1, false, 0, 7, false⟩,
    ⟨38845, 7, 0, 0, false, 11, 6, true⟩,
    ⟨1243026, 12, 0, 4, true, 2, 7, true⟩,
    ⟨310806, 10, 0, 2, false, 7, 5, false⟩,
    ⟨621603, 11, 0, 2, false, 3, 4, false⟩,
    ⟨4972590, 14, 0, 4, false, 9, 12, true⟩,
    ⟨9945108, 15, 0, 2, false, 8, 9, false⟩],
      (15, 1)⟩ : TriplingAffineCofactorChart).checked clock31EarlySecond607Family = true := by decide

private theorem clock31EarlySecond607Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 607) (hprice : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 5 * v) := by
  simpa only [clock31EarlySecond607Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock31EarlySecond607Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock31EarlySecond283Family : TriplingAffineCofactorFamily :=
  ⟨486, 283, 2 ^ 27, 1, 0, 3 ^ 5, 0⟩

private theorem clock31EarlySecond283Checked :
    (⟨0, 0, [
    ⟨27820026, 16, 0, 2, false, 0, 15, false⟩,
    ⟨140838886, 12, 4, 0, false, 9, 5, false⟩,
    ⟨1738746, 12, 0, 4, true, 11, 11, true⟩,
    ⟨434736, 10, 0, 2, false, 5, 3, false⟩,
    ⟨1738938, 12, 0, 1, false, 0, 2, false⟩,
    ⟨6955716, 14, 0, 1, false, 12, 14, false⟩,
    ⟨217353, 9, 0, 1, false, 14, 9, false⟩,
    ⟨869382, 11, 0, 2, false, 7, 9, false⟩,
    ⟨1738755, 12, 0, 2, false, 3, 4, false⟩],
      (12, 1)⟩ : TriplingAffineCofactorChart).checked clock31EarlySecond283Family = true := by decide

private theorem clock31EarlySecond283Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 283) (hprice : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 5 * v) := by
  simpa only [clock31EarlySecond283Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock31EarlySecond283Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock31EarlySecond445Family : TriplingAffineCofactorFamily :=
  ⟨486, 445, 2 ^ 20, 1, 0, 3 ^ 5, 0⟩

private theorem clock31EarlySecond445Checked :
    (⟨0, 0, [
    ⟨1367040, 11, 0, 1, false, 0, 10, false⟩,
    ⟨249143032, 9, 6, 0, false, 5, 3, false⟩,
    ⟨1399848912, 21, 0, 3, true, 5, 17, false⟩,
    ⟨10936326, 14, 0, 1, true, 15, 8, false⟩],
      (14, 1)⟩ : TriplingAffineCofactorChart).checked clock31EarlySecond445Family = true := by decide

private theorem clock31EarlySecond445Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 445) (hprice : 2 ^ 20 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 5 * v) := by
  simpa only [clock31EarlySecond445Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock31EarlySecond445Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock31EarlySecond1093Family : TriplingAffineCofactorFamily :=
  ⟨1458, 1093, 2 ^ 24, 1, 0, 3 ^ 5, 0⟩

private theorem clock31EarlySecond1093Checked :
    (⟨0, 0, [
    ⟨71630848, 17, 0, 0, false, 0, 16, false⟩,
    ⟨293399953272, 29, 0, 3, true, 3, 15, false⟩,
    ⟨9168748596, 24, 0, 2, true, 21, 16, false⟩,
    ⟨143261706, 18, 0, 1, true, 18, 12, false⟩,
    ⟨8953858, 14, 0, 0, true, 12, 8, false⟩],
      (14, 1)⟩ : TriplingAffineCofactorChart).checked clock31EarlySecond1093Family = true := by decide

private theorem clock31EarlySecond1093Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 1093) (hprice : 2 ^ 24 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 5 * v) := by
  simpa only [clock31EarlySecond1093Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock31EarlySecond1093Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock31EarlyThirdLowerFamily : TriplingAffineCofactorFamily :=
  ⟨486, 49, 2 ^ 26, 1, 0, 3 ^ 5, 0⟩

private theorem clock31EarlyThirdLowerChecked :
    (⟨0, 0, [
    ⟨2358, 5, 0, 2, false, 1, 5, false⟩,
    ⟨4707, 6, 0, 2, false, 3, 4, false⟩,
    ⟨1765, 3, 1, 0, false, 3, 0, true⟩,
    ⟨37641, 9, 0, 1, false, 2, 8, false⟩,
    ⟨4817016, 16, 0, 3, false, 7, 14, false⟩,
    ⟨7225516, 15, 1, 0, false, 13, 12, false⟩,
    ⟨19268040, 18, 0, 1, true, 12, 15, false⟩],
      (18, 1)⟩ : TriplingAffineCofactorChart).checked clock31EarlyThirdLowerFamily = true := by decide

private theorem clock31EarlyThirdLowerComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 49) (hprice : 2 ^ 26 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 5 * v) := by
  simpa only [clock31EarlyThirdLowerFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock31EarlyThirdLowerChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock31EarlyThirdUpper103Family : TriplingAffineCofactorFamily :=
  ⟨972, 103, 2 ^ 27, 1, 0, 3 ^ 3, 0⟩

private theorem clock31EarlyThirdUpper103Checked :
    (⟨0, 0, [
    ⟨648019548, 23, 0, 3, false, 0, 21, false⟩,
    ⟨162004626, 21, 0, 2, false, 15, 13, false⟩,
    ⟨316413, 12, 0, 3, true, 21, 12, true⟩],
      (11, 1)⟩ : TriplingAffineCofactorChart).checked clock31EarlyThirdUpper103Family = true := by decide

private theorem clock31EarlyThirdUpper103Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 103) (hprice : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 3 * v) := by
  simpa only [clock31EarlyThirdUpper103Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock31EarlyThirdUpper103Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock31EarlyThirdUpper589Family : TriplingAffineCofactorFamily :=
  ⟨972, 589, 2 ^ 26, 1, 0, 3 ^ 3, 0⟩

private theorem clock31EarlyThirdUpper589Checked :
    (⟨0, 0, [
    ⟨113085, 8, 0, 2, false, 0, 6, true⟩,
    ⟨226161, 9, 0, 2, false, 2, 3, true⟩,
    ⟨113076, 8, 0, 4, true, 9, 8, true⟩,
    ⟨7074, 4, 0, 3, false, 4, 0, false⟩,
    ⟨28278, 6, 0, 2, false, 0, 2, true⟩,
    ⟨904716, 11, 0, 3, false, 3, 8, true⟩],
      (10, 1)⟩ : TriplingAffineCofactorChart).checked clock31EarlyThirdUpper589Family = true := by decide

private theorem clock31EarlyThirdUpper589Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 589) (hprice : 2 ^ 26 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 3 * v) := by
  simpa only [clock31EarlyThirdUpper589Family, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock31EarlyThirdUpper589Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock31EarlyThirdUpperEndFamily : TriplingAffineCofactorFamily :=
  ⟨486, 103, 2 ^ 27, 3 ^ 3, 0, 3 ^ 5, 0⟩

private theorem clock31EarlyThirdUpperEndChecked :
    (⟨0, 0, [
    ⟨11125, 3, 2, 0, false, 1, 3, true⟩,
    ⟨158212, 10, 0, 0, false, 2, 9, false⟩,
    ⟨2531361, 14, 0, 1, false, 9, 13, false⟩,
    ⟨1423891, 10, 2, 0, false, 8, 4, false⟩],
      (10, 1)⟩ : TriplingAffineCofactorChart).checked clock31EarlyThirdUpperEndFamily = true := by decide

private theorem clock31EarlyThirdUpperEndComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 103) (hprice : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 3 * v) ↔ P (3 ^ 5 * v) := by
  simpa only [clock31EarlyThirdUpperEndFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock31EarlyThirdUpperEndChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock31EarlyFourthFamily : TriplingAffineCofactorFamily :=
  ⟨162, 157, 2 ^ 25, 1, 0, 3 ^ 5, 0⟩

private theorem clock31EarlyFourthChecked :
    (⟨0, 0, [
    ⟨22626, 5, 0, 3, false, 1, 5, true⟩,
    ⟨45225, 6, 0, 3, false, 3, 4, true⟩,
    ⟨4240, 1, 1, 0, false, 5, 0, true⟩,
    ⟨50878, 3, 2, 0, false, 0, 2, false⟩,
    ⟨11577420, 14, 0, 2, false, 3, 14, false⟩,
    ⟨361755, 9, 0, 2, false, 14, 9, false⟩,
    ⟨2893896, 12, 0, 2, false, 7, 10, false⟩,
    ⟨11575578, 14, 0, 1, false, 0, 2, false⟩,
    ⟨406954, 6, 2, 0, true, 11, 3, false⟩,
    ⟨5787702, 13, 0, 2, false, 4, 11, false⟩,
    ⟨11575395, 14, 0, 2, false, 3, 4, false⟩,
    ⟨2170387, 10, 1, 0, false, 8, 4, false⟩],
      (10, 1)⟩ : TriplingAffineCofactorChart).checked clock31EarlyFourthFamily = true := by decide

private theorem clock31EarlyFourthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 157) (hprice : 2 ^ 25 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 5 * v) := by
  simpa only [clock31EarlyFourthFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock31EarlyFourthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock31EarlyFifthSixthFamily : TriplingAffineCofactorFamily :=
  ⟨486, 157, 2 ^ 21, 1, 0, 3 ^ 5, 0⟩

private theorem clock31EarlyFifthSixthChecked :
    (⟨0, 0, [
    ⟨482304, 11, 0, 1, false, 0, 10, false⟩,
    ⟨185204710, 18, 1, 0, true, 4, 11, false⟩,
    ⟨263699686, 9, 7, 0, false, 14, 5, false⟩,
    ⟨3951033984, 24, 0, 3, true, 7, 22, false⟩,
    ⟨7716879, 15, 0, 2, true, 20, 11, false⟩],
      (15, 1)⟩ : TriplingAffineCofactorChart).checked clock31EarlyFifthSixthFamily = true := by decide

private theorem clock31EarlyFifthSixthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 157) (hprice : 2 ^ 21 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 5 * v) := by
  simpa only [clock31EarlyFifthSixthFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock31EarlyFifthSixthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock31EarlySeventhFamily : TriplingAffineCofactorFamily :=
  ⟨4374, 643, 2 ^ 15, 1, 0, 3 ^ 5, 0⟩

private theorem clock31EarlySeventhChecked :
    (⟨0, 0, [
    ⟨10288, 5, 1, 0, false, 0, 4, false⟩,
    ⟨438948, 12, 0, 2, true, 0, 7, false⟩,
    ⟨112373676, 20, 0, 3, false, 3, 11, false⟩,
    ⟨987652, 10, 2, 0, false, 19, 9, false⟩,
    ⟨14046562, 17, 0, 0, false, 9, 16, false⟩],
      (17, 1)⟩ : TriplingAffineCofactorChart).checked clock31EarlySeventhFamily = true := by decide

private theorem clock31EarlySeventhComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 643) (hprice : 2 ^ 15 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 5 * v) := by
  simpa only [clock31EarlySeventhFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock31EarlySeventhChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock31EarlySixToSevenFamily : TriplingAffineCofactorFamily :=
  ⟨18, 13, 2 ^ 18, 3 ^ 6, 0, 3 ^ 7, 0⟩

private theorem clock31EarlySixToSevenChecked :
    (⟨0, 0, [
    ⟨8626347, 14, 0, 2, true, 1, 14, false⟩,
    ⟨34504812, 16, 0, 3, false, 13, 15, false⟩,
    ⟨8626233, 14, 0, 1, false, 15, 13, false⟩],
      (14, 1)⟩ : TriplingAffineCofactorChart).checked clock31EarlySixToSevenFamily = true := by decide

private theorem clock31EarlySixToSevenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 18 = 13) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 6 * v) ↔ P (3 ^ 7 * v) := by
  simpa only [clock31EarlySixToSevenFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock31EarlySixToSevenChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock31EarlySevenToEightFamily : TriplingAffineCofactorFamily :=
  ⟨2, 1, 442388, 3 ^ 7, 0, 3 ^ 8, 0⟩

private theorem clock31EarlySevenToEightChecked :
    (⟨0, 0, [
    ⟨5972481, 14, 0, 3, true, 1, 14, false⟩,
    ⟨11944449, 15, 0, 3, true, 13, 14, false⟩],
      (15, 1)⟩ : TriplingAffineCofactorChart).checked clock31EarlySevenToEightFamily = true := by decide

private theorem clock31EarlySevenToEightComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 2 = 1) (hprice : 442388 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 7 * v) ↔ P (3 ^ 8 * v) := by
  simpa only [clock31EarlySevenToEightFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock31EarlySevenToEightChecked hr
      (Nat.mod_one _).symm hprice hbelow

private theorem clock31EarlyLowResidue {d D u v r : ℕ}
    (hshape : 3 ^ D * u = 1 + 2 ^ 31 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hr : r < 2 * 3 ^ (D + 2)) (hrodd : Odd r)
    (hcop : Nat.Coprime (3 ^ (D + 2)) (2 ^ (d + 31))) (hcop₂ : Nat.Coprime 2 (3 ^ (D + 2)))
    (htest : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 31) * r) (3 ^ D)) :
    v % (2 * 3 ^ (D + 2)) = r := by
  let k := (2 ^ d * u) / 9
  have hu : 2 ^ d * u = 1 + 9 * k := by
    dsimp [k]
    rw [← hadm]
    exact (Nat.mod_add_div _ _).symm
  have hprod : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 31) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  have hm : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 31) * v) (3 ^ D) := by
    change (2 ^ d + 2 ^ (d + 31) * v) % (3 ^ (D + 2)) = 3 ^ D % (3 ^ (D + 2))
    rw [← hprod, hu, show 3 ^ D * (1 + 9 * k) = 3 ^ D + 3 ^ (D + 2) * k by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left]
  have hternary := (Nat.ModEq.add_left_cancel' (2 ^ d) (hm.trans htest.symm)).cancel_left_of_coprime hcop
  have hparity : Nat.ModEq 2 v r := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hrodd).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop₂).mp ⟨hparity, hternary⟩
  change v % (2 * 3 ^ (D + 2)) = r % (2 * 3 ^ (D + 2)) at hboth
  rwa [Nat.mod_eq_of_lt hr] at hboth

private theorem clock31EarlySecondSplit {v : ℕ} (hr : v % 162 = 121) :
    v % 486 = 121 ∨ v % 486 = 283 ∨ v % 486 = 445 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 162 ∣ 486)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 486)
  omega

private theorem clock31EarlySecond121Split {v : ℕ} (hr : v % 486 = 121) :
    v % 1458 = 121 ∨ v % 1458 = 607 ∨ v % 1458 = 1093 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 1458)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 1458)
  omega

private theorem clock31EarlyThirdUpperSplit {v : ℕ} (hr : v % 486 = 103) :
    v % 972 = 103 ∨ v % 972 = 589 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 972)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 972)
  omega

def triplingClockThirtyOneEarlyShallowExponent (D : ℕ) : ℕ :=
  if D = 2 then 14 else if D = 3 then 13 else if D ≤ 5 then 11 else
    if D = 6 then 10 else if D ≤ 8 then 8 else if D = 9 then 7 else 6

def triplingClockThirtyOneEarlyShallowPrice (d D : ℕ) : ℕ :=
  if D = 2 then 2 ^ 27 else if D = 3 then (if d = 0 then 2 ^ 26 else 2 ^ 27) else
    if D = 4 then 2 ^ 25 else if D = 5 then 2 ^ 22 else if D = 6 then 2 ^ 21 else 2 ^ 18

private theorem clock31EarlyBudgetCheck : ∀ D : Fin 11, ∀ d : Fin 9, 2 ≤ D.val →
    (D.val = d.val + 2 ∨ D.val = d.val + 3) →
    3 ^ D.val * triplingClockThirtyOneEarlyShallowPrice d.val D.val ≤ 2 ^ (d.val + 31) := by decide

theorem triplingClockThirtyOneEarlyShallowBudget {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 31 * v) :
    triplingClockThirtyOneEarlyShallowPrice d D * v ≤ 2 ^ d * u := by
  have hcoef := clock31EarlyBudgetCheck ⟨D, by omega⟩ ⟨d, by omega⟩ hlo hphase
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 31) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock31EarlySecondPrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 121) (hprice : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ 5 * v) := by
  rcases clock31EarlySecondSplit hr with hs | hs | hs
  · rcases clock31EarlySecond121Split hs with ht | ht | ht
    · exact clock31EarlySecond121Comparison hp hW ht
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 12 ≤ 2 ^ 27)).trans hprice) hbelow
    · exact clock31EarlySecond607Comparison hp hW ht hprice hbelow
    · exact clock31EarlySecond1093Comparison hp hW ht
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 24 ≤ 2 ^ 27)).trans hprice) hbelow
  · exact clock31EarlySecond283Comparison hp hW hs hprice hbelow
  · exact clock31EarlySecond445Comparison hp hW hs
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 20 ≤ 2 ^ 27)).trans hprice) hbelow

private theorem clock31EarlyThirdHighPrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 103) (hprice : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ 5 * v) := by
  have h3 : P v ↔ P (3 ^ 3 * v) := by
    rcases clock31EarlyThirdUpperSplit hr with hs | hs
    · exact clock31EarlyThirdUpper103Comparison hp hW hs hprice hbelow
    · exact clock31EarlyThirdUpper589Comparison hp hW hs
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 26 ≤ 2 ^ 27)).trans hprice) hbelow
  exact h3.trans (clock31EarlyThirdUpperEndComparison hp hW hr hprice hbelow)

private theorem clock31EarlyAvoid {c m n r : ℕ} (hm : n ∣ m) (hr : c % n ≠ r % n) :
    c % m ≠ r := by
  intro he
  have hh := congrArg (fun x : ℕ => x % n) he
  rw [Nat.mod_mod_of_dvd _ hm] at hh
  exact hr hh

private theorem clock31EarlyFiveToSix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v M n r : ℕ} (hv : Odd v) (hr : v % M = r)
    (hnM : n ∣ M) (hn9 : 9 ∣ n) (hn243 : n ∣ 243)
    (ht : (2 + 8192 * r) % 9 = 1 ∧ (2 + 8192 * r) % n ≠ 1 % n ∧
      (2 + 8192 * r) % n ≠ 226 % n)
    (hprice : 2 ^ 14 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 5 * v) ↔ P (3 ^ 6 * v) := by
  let c := 2 + 8192 * v
  have hm : Nat.ModEq n v r := by
    change v % n = r % n
    rw [← Nat.mod_mod_of_dvd v hnM, hr]
  have hc : c % n = (2 + 8192 * r) % n := (hm.mul_left 8192).add_left 2
  have hmod : c % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd c hn9, hc, Nat.mod_mod_of_dvd _ hn9]
    exact ht.1
  have h16 : c % 16 = 2 := by dsimp [c]; omega
  have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have hlight := triplingEvenHelper_weight_of_residues hW he (by omega) (by omega)
    (clock31EarlyAvoid hn243 (by rw [hc]; exact ht.2.1))
    (clock31EarlyAvoid hn243 (by rw [hc]; exact ht.2.2))
  have hlt : c < 2 ^ 14 * v := by
    dsimp [c]
    have := hv.pos
    omega
  exact triplingPositive_nextPure_fromTwo hp (i := 5) (by decide) hv hmod
    (hlight.le.trans_lt (hlt.trans_le (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))) hbelow

/-- A short 19/170 comparison at phase seven avoids the extra ternary guard
of the longer entry. From phase eight onward the original pure interval applies. -/
theorem triplingPositive_pureWindowFromSeven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v z : ℕ} (hv : Odd v) (hz : 7 ≤ z)
    (hprice : triplingPositiveNineteenWindowPrice z * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ 7 * v) ↔ P (3 ^ z * v) := by
  by_cases h7 : z = 7
  · subst z
    rfl
  have h8 : 8 ≤ z := by omega
  have hcoef : 442388 ≤ triplingPositiveNineteenWindowPrice z := by
    change 20 + 2 ^ 14 * 3 ^ 3 ≤ 20 + 2 ^ 14 * 3 ^ (z - 5)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) _
  have hfirst := clock31EarlySevenToEightComparison hp hW (Nat.odd_iff.mp hv)
    ((Nat.mul_le_mul_right v hcoef).trans hprice) hbelow
  exact hfirst.trans (triplingPositive_pureWindowFromNineteen hp hW hv (by decide) h8
    (Or.inl (by decide : 8 ≤ 8)) hprice hbelow)

private theorem clock31EarlyFinish {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v z : ℕ} (hv : Odd v) (hr : v % 18 = 13) (hz : 7 ≤ z)
    (hsmall : 2 ^ 18 * v ≤ b) (hprice : triplingPositiveNineteenWindowPrice z * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ 6 * v) ↔ P (3 ^ z * v) :=
  (clock31EarlySixToSevenComparison hp hW hr hsmall hbelow).trans
    (triplingPositive_pureWindowFromSeven hp hW hv hz hprice hbelow)

private theorem clock31EarlyPure {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 31 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockThirtyOneEarlyShallowPrice d D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (3 ^ (triplingClockThirtyOneEarlyShallowExponent D - 1) * v) := by
  have h18 : v % 18 = 13 :=
    triplingUpperCofactorResidue (m := 2) (r := 13) hlo (by decide) hshape hv (by decide)
  have finish (z B : ℕ) (hz : 7 ≤ z) (hsmall : 2 ^ 18 ≤ B)
      (hcoef : triplingPositiveNineteenWindowPrice z ≤ B) (hr : B * v ≤ b)
      (hin : P v ↔ P (3 ^ 6 * v)) : P v ↔ P (3 ^ z * v) :=
    hin.trans (clock31EarlyFinish hp hW hv h18 hz
      ((Nat.mul_le_mul_right v hsmall).trans hr) ((Nat.mul_le_mul_right v hcoef).trans hr) hbelow)
  by_cases h2 : D = 2
  · subst D
    have hd : d = 0 := by omega
    subst d
    have hr : v % 162 = 121 := clock31EarlyLowResidue (r := 121) hshape hadm hv
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hraw : 2 ^ 27 * v ≤ b := hprice
    have h5 := clock31EarlySecondPrefix hp hW hr hraw hbelow
    have h6 := h5.trans (clock31EarlyFiveToSix hp hW (n := 81) hv hr
      (by decide) (by decide) (by decide) (by decide)
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 14 ≤ 2 ^ 27)).trans hraw) hbelow)
    exact finish 13 (2 ^ 27) (by decide) (by decide) (by decide) hraw h6
  by_cases h3 : D = 3
  · subst D
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · have hr : v % 486 = 49 := clock31EarlyLowResidue (r := 49) hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      have hraw : 2 ^ 26 * v ≤ b := hprice
      have h5 := clock31EarlyThirdLowerComparison hp hW hr hraw hbelow
      have h6 := h5.trans (clock31EarlyFiveToSix hp hW (n := 81) hv hr
        (by decide) (by decide) (by decide) (by decide)
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 14 ≤ 2 ^ 26)).trans hraw) hbelow)
      exact finish 12 (2 ^ 26) (by decide) (by decide) (by decide) hraw h6
    · have hr : v % 486 = 103 := clock31EarlyLowResidue (r := 103) hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      have hraw : 2 ^ 27 * v ≤ b := hprice
      have h5 := clock31EarlyThirdHighPrefix hp hW hr hraw hbelow
      have h6 := h5.trans (clock31EarlyFiveToSix hp hW (n := 243) hv hr
        (by decide) (by decide) (by decide) (by decide)
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 14 ≤ 2 ^ 27)).trans hraw) hbelow)
      exact finish 12 (2 ^ 27) (by decide) (by decide) (by decide) hraw h6
  have hr162 : v % 162 = 157 :=
    triplingUpperCofactorResidue (m := 4) (r := 157) (by omega) (by decide) hshape hv (by decide)
  have toSix (B : ℕ) (hcoef : 2 ^ 14 ≤ B) (hrank : B * v ≤ b)
      (h5 : P v ↔ P (3 ^ 5 * v)) : P v ↔ P (3 ^ 6 * v) :=
    h5.trans (clock31EarlyFiveToSix hp hW (n := 81) hv hr162
      (by decide) (by decide) (by decide) (by decide)
      ((Nat.mul_le_mul_right v hcoef).trans hrank) hbelow)
  by_cases h4 : D = 4
  · subst D
    have hraw : 2 ^ 25 * v ≤ b := hprice
    have h5 := clock31EarlyFourthComparison hp hW hr162 hraw hbelow
    exact finish 10 (2 ^ 25) (by decide) (by decide) (by decide) hraw
      (toSix (2 ^ 25) (by decide) hraw h5)
  by_cases h6 : D ≤ 6
  · have hr486 : v % 486 = 157 :=
      triplingUpperCofactorResidue (m := 5) (r := 157) (by omega) (by decide) hshape hv (by decide)
    rcases (show D = 5 ∨ D = 6 by omega) with rfl | rfl
    · have hraw : 2 ^ 22 * v ≤ b := hprice
      have h5 := clock31EarlyFifthSixthComparison hp hW hr486
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 21 ≤ 2 ^ 22)).trans hraw) hbelow
      exact finish 10 (2 ^ 22) (by decide) (by decide) (by decide) hraw
        (toSix (2 ^ 22) (by decide) hraw h5)
    · have hraw : 2 ^ 21 * v ≤ b := hprice
      have h5 := clock31EarlyFifthSixthComparison hp hW hr486 hraw hbelow
      exact finish 9 (2 ^ 21) (by decide) (by decide) (by decide) hraw
        (toSix (2 ^ 21) (by decide) hraw h5)
  have hr : v % 4374 = 643 :=
    triplingUpperCofactorResidue (m := 7) (r := 643) (by omega) (by decide) hshape hv (by decide)
  have hraw : 2 ^ 18 * v ≤ b := by
    simpa only [triplingClockThirtyOneEarlyShallowPrice, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right h4, ite_eq_right (show D ≠ 5 by omega), ite_eq_right (show D ≠ 6 by omega)] using hprice
  have h5 := clock31EarlySeventhComparison hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 15 ≤ 2 ^ 18)).trans hraw) hbelow
  have h6' := toSix (2 ^ 18) (by decide) hraw h5
  rcases (show D = 7 ∨ D = 8 ∨ D = 9 ∨ D = 10 by omega) with rfl | rfl | rfl | rfl
  · exact finish 7 (2 ^ 18) (by decide) (by decide) (by decide) hraw h6'
  · exact finish 7 (2 ^ 18) (by decide) (by decide) (by decide) hraw h6'
  · exact h6'
  · exact h5

theorem triplingClockThirtyOneEarlyShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 31 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockThirtyOneEarlyShallowPrice d D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (1 + 3 ^ triplingClockThirtyOneEarlyShallowExponent D * v) := by
  let E := triplingClockThirtyOneEarlyShallowExponent D
  have he : 1 ≤ E := by
    dsimp [E, triplingClockThirtyOneEarlyShallowExponent]
    split_ifs <;> decide
  have h := triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)
  have hterminal : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
    simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using h
  exact (clock31EarlyPure hp hW hlo hhi hphase hshape hv hadm hprice hbelow).trans hterminal.symm

private theorem clock31EarlyReference : ∀ D : Fin 11, 2 ≤ D.val →
    TriplingScaledClockReplay D.val 31 0 (triplingClockThirtyOneEarlyShallowExponent D.val) 1 1 := by decide

theorem triplingClockThirtyOneEarlyShallowLanding {D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hshape : 3 ^ D * u = 1 + 2 ^ 31 * v) :
    shortcutStep^[31] u = 1 + 3 ^ triplingClockThirtyOneEarlyShallowExponent D * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (31 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hland, hodds⟩ := clock31EarlyReference ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (Nat.zero_le D) hx hland hodds

private theorem clock31EarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem triplingAgreement_of_clockThirtyOneEarlyShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 31 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hshape
    omega
  have hleft := (clock31EarlyLabel hp (shortcutFork_halvings d u)).trans
    (clock31EarlyLabel hp (triplingClockThirtyOneEarlyShallowLanding hlo hhi hshape))
  have hcmp := triplingClockThirtyOneEarlyShallowComparison hp hW hlo hhi hphase hshape hv hadm
    (triplingClockThirtyOneEarlyShallowBudget hlo hhi hphase hshape) hbelow
  exact hleft.trans (hcmp.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 31) hphase hshape).symm)

#print axioms triplingPositive_pureWindowFromSeven
#print axioms triplingClockThirtyOneEarlyShallowBudget
#print axioms triplingClockThirtyOneEarlyShallowComparison
#print axioms triplingClockThirtyOneEarlyShallowLanding
#print axioms triplingAgreement_of_clockThirtyOneEarlyShallow

end CollatzConjecture
