import Collatz.Ledger.TriplingClockThirtyFiveEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 700

private theorem clock29EarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private def clock29EarlySecond403Family : TriplingAffineCofactorFamily :=
  ⟨1458, 403, 2 ^ 18, 1, 0, 3 ^ 4, 0⟩

private theorem clock29EarlySecond403Checked :
    (⟨0, 0, [
    ⟨103168, 9, 0, 0, false, 0, 8, false⟩,
    ⟨56407096, 7, 7, 0, false, 5, 3, false⟩,
    ⟨105644016, 19, 0, 2, true, 5, 17, false⟩,
    ⟨825346, 12, 0, 0, true, 15, 8, false⟩],
      (12, 1)⟩ : TriplingAffineCofactorChart).checked clock29EarlySecond403Family = true := by decide

private theorem clock29EarlySecond403Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 403) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 4 * v) := by
  simpa only [clock29EarlySecond403Family, one_mul, add_zero, zero_add] using
    triplingAgreement_of_affineCofactorChart hp hW clock29EarlySecond403Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock29EarlySecond889Family : TriplingAffineCofactorFamily :=
  ⟨1458, 889, 2 ^ 17, 1, 0, 3 ^ 4, 0⟩

private theorem clock29EarlySecond889Checked :
    (⟨0, 0, [
    ⟨227584, 9, 0, 0, false, 0, 8, false⟩,
    ⟨36868600, 10, 4, 0, false, 2, 3, false⟩,
    ⟨1864367712, 22, 0, 3, true, 5, 17, false⟩,
    ⟨1820674, 12, 0, 0, true, 18, 8, false⟩],
      (12, 1)⟩ : TriplingAffineCofactorChart).checked clock29EarlySecond889Family = true := by decide

private theorem clock29EarlySecond889Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 889) (hprice : 2 ^ 17 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 4 * v) := by
  simpa only [clock29EarlySecond889Family, one_mul, add_zero, zero_add] using
    triplingAgreement_of_affineCofactorChart hp hW clock29EarlySecond889Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock29EarlySecond1375Family : TriplingAffineCofactorFamily :=
  ⟨1458, 1375, 2 ^ 14, 1, 0, 3 ^ 4, 0⟩

private theorem clock29EarlySecond1375Checked :
    (⟨0, 0, [
    ⟨360448002, 19, 0, 3, true, 0, 18, false⟩,
    ⟨2816002, 12, 0, 0, true, 15, 8, false⟩],
      (12, 1)⟩ : TriplingAffineCofactorChart).checked clock29EarlySecond1375Family = true := by decide

private theorem clock29EarlySecond1375Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 1375) (hprice : 2 ^ 14 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 4 * v) := by
  simpa only [clock29EarlySecond1375Family, one_mul, add_zero, zero_add] using
    triplingAgreement_of_affineCofactorChart hp hW clock29EarlySecond1375Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock29EarlySecond1213Family : TriplingAffineCofactorFamily :=
  ⟨1458, 1213, 2 ^ 18, 1, 0, 3 ^ 4, 0⟩

private theorem clock29EarlySecond1213Checked :
    (⟨0, 0, [
    ⟨310528, 9, 0, 0, false, 0, 8, false⟩,
    ⟨169781176, 7, 7, 0, false, 5, 3, false⟩,
    ⟨317980656, 19, 0, 2, true, 5, 17, false⟩,
    ⟨2484226, 12, 0, 0, true, 15, 8, false⟩],
      (12, 1)⟩ : TriplingAffineCofactorChart).checked clock29EarlySecond1213Family = true := by decide

private theorem clock29EarlySecond1213Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 1213) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 4 * v) := by
  simpa only [clock29EarlySecond1213Family, one_mul, add_zero, zero_add] using
    triplingAgreement_of_affineCofactorChart hp hW clock29EarlySecond1213Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock29EarlyThirdLowerFamily : TriplingAffineCofactorFamily :=
  ⟨486, 439, 2 ^ 17, 1, 0, 3 ^ 4, 0⟩

private theorem clock29EarlyThirdLowerChecked :
    (⟨0, 0, [
    ⟨10539, 4, 0, 2, false, 1, 4, false⟩,
    ⟨42150, 6, 0, 1, false, 0, 2, false⟩,
    ⟨5395113, 13, 0, 3, false, 0, 7, false⟩,
    ⟨42148, 6, 0, 0, false, 10, 3, false⟩,
    ⟨10789713, 14, 0, 3, false, 4, 12, false⟩,
    ⟨10788984, 14, 0, 3, false, 12, 12, false⟩,
    ⟨2560276, 4, 5, 0, false, 13, 3, false⟩,
    ⟨43155919, 16, 0, 0, true, 4, 16, false⟩,
    ⟨2022931, 10, 1, 0, false, 16, 10, false⟩],
      (10, 1)⟩ : TriplingAffineCofactorChart).checked clock29EarlyThirdLowerFamily = true := by decide

private theorem clock29EarlyThirdLowerComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 439) (hprice : 2 ^ 17 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 4 * v) := by
  simpa only [clock29EarlyThirdLowerFamily, one_mul, add_zero, zero_add] using
    triplingAgreement_of_affineCofactorChart hp hW clock29EarlyThirdLowerChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock29EarlyThirdUpperFamily : TriplingAffineCofactorFamily :=
  ⟨486, 169, 2 ^ 24, 1, 0, 3 ^ 4, 0⟩

private theorem clock29EarlyThirdUpperChecked :
    (⟨0, 0, [
    ⟨64908, 8, 0, 3, false, 1, 8, true⟩,
    ⟨389440, 9, 1, 0, false, 2, 3, false⟩,
    ⟨2077011, 13, 0, 2, true, 8, 12, false⟩,
    ⟨4153626, 14, 0, 3, false, 13, 14, false⟩,
    ⟨2076705, 13, 0, 3, false, 12, 11, false⟩,
    ⟨16613676, 16, 0, 2, false, 6, 9, false⟩,
    ⟨12460258, 14, 1, 0, true, 9, 7, false⟩],
      (14, 1)⟩ : TriplingAffineCofactorChart).checked clock29EarlyThirdUpperFamily = true := by decide

private theorem clock29EarlyThirdUpperComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 169) (hprice : 2 ^ 24 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 4 * v) := by
  simpa only [clock29EarlyThirdUpperFamily, one_mul, add_zero, zero_add] using
    triplingAgreement_of_affineCofactorChart hp hW clock29EarlyThirdUpperChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock29EarlyFourthLowerFamily : TriplingAffineCofactorFamily :=
  ⟨486, 223, 2 ^ 15, 1, 0, 3 ^ 4, 0⟩

private theorem clock29EarlyFourthLowerChecked :
    (⟨0, 0, [
    ⟨1370304, 12, 0, 3, false, 1, 12, false⟩,
    ⟨5481192, 14, 0, 1, false, 8, 10, false⟩,
    ⟨10962381, 15, 0, 1, false, 5, 6, false⟩,
    ⟨867142, 5, 4, 0, true, 13, 3, false⟩,
    ⟨72262, 3, 3, 0, true, 2, 0, false⟩,
    ⟨1370286, 12, 0, 2, false, 0, 9, false⟩,
    ⟨10961496, 15, 0, 2, false, 12, 15, false⟩,
    ⟨4110562, 12, 1, 0, true, 10, 7, false⟩,
    ⟨685074, 11, 0, 1, false, 10, 9, false⟩,
    ⟨10961010, 15, 0, 2, false, 8, 12, false⟩],
      (15, 1)⟩ : TriplingAffineCofactorChart).checked clock29EarlyFourthLowerFamily = true := by decide

private theorem clock29EarlyFourthLowerComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 223) (hprice : 2 ^ 15 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 4 * v) := by
  simpa only [clock29EarlyFourthLowerFamily, one_mul, add_zero, zero_add] using
    triplingAgreement_of_affineCofactorChart hp hW clock29EarlyFourthLowerChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock29EarlyFourthUpperFamily : TriplingAffineCofactorFamily :=
  ⟨486, 61, 2 ^ 23, 1, 0, 3 ^ 4, 0⟩

private theorem clock29EarlyFourthUpperChecked :
    (⟨0, 0, [
    ⟨1535115168, 24, 0, 2, false, 0, 23, false⟩,
    ⟨323813350, 17, 3, 0, false, 24, 17, false⟩,
    ⟨5996538, 16, 0, 3, true, 11, 10, false⟩,
    ⟨749583, 13, 0, 2, true, 14, 11, false⟩],
      (13, 1)⟩ : TriplingAffineCofactorChart).checked clock29EarlyFourthUpperFamily = true := by decide

private theorem clock29EarlyFourthUpperComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 61) (hprice : 2 ^ 23 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 4 * v) := by
  simpa only [clock29EarlyFourthUpperFamily, one_mul, add_zero, zero_add] using
    triplingAgreement_of_affineCofactorChart hp hW clock29EarlyFourthUpperChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock29EarlyFifthSixthFamily : TriplingAffineCofactorFamily :=
  ⟨486, 385, 2 ^ 19, 1, 0, 3 ^ 4, 0⟩

private theorem clock29EarlyFifthSixthChecked :
    (⟨0, 0, [
    ⟨295680, 9, 0, 1, false, 0, 8, false⟩,
    ⟨53887672, 7, 6, 0, false, 5, 3, false⟩,
    ⟨107775343, 8, 6, 0, false, 5, 6, false⟩,
    ⟨2422210176, 22, 0, 3, true, 2, 16, false⟩,
    ⟨4730895, 13, 0, 2, true, 20, 11, false⟩],
      (13, 1)⟩ : TriplingAffineCofactorChart).checked clock29EarlyFifthSixthFamily = true := by decide

private theorem clock29EarlyFifthSixthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 385) (hprice : 2 ^ 19 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 4 * v) := by
  simpa only [clock29EarlyFifthSixthFamily, one_mul, add_zero, zero_add] using
    triplingAgreement_of_affineCofactorChart hp hW clock29EarlyFifthSixthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock29EarlySeventhFamily : TriplingAffineCofactorFamily :=
  ⟨4374, 385, 2 ^ 19, 1, 0, 3 ^ 4, 0⟩

private theorem clock29EarlySeventhChecked :
    (⟨0, 0, [
    ⟨98560, 9, 1, 0, false, 0, 8, false⟩,
    ⟨113541094, 16, 3, 0, true, 4, 11, false⟩,
    ⟨538268925, 23, 0, 1, true, 14, 21, false⟩,
    ⟨269134464, 22, 0, 1, true, 10, 9, false⟩,
    ⟨525655, 13, 0, 0, true, 20, 11, false⟩],
      (13, 1)⟩ : TriplingAffineCofactorChart).checked clock29EarlySeventhFamily = true := by decide

private theorem clock29EarlySeventhComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 385) (hprice : 2 ^ 19 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 4 * v) := by
  simpa only [clock29EarlySeventhFamily, one_mul, add_zero, zero_add] using
    triplingAgreement_of_affineCofactorChart hp hW clock29EarlySeventhChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock29EarlyFiveToSixFamily : TriplingAffineCofactorFamily :=
  ⟨162, 61, 2 ^ 18, 3 ^ 5, 0, 3 ^ 6, 0⟩

private theorem clock29EarlyFiveToSixChecked :
    (⟨0, 0, [
    ⟨287835228, 20, 0, 3, false, 1, 20, false⟩,
    ⟨2529802, 10, 2, 0, true, 10, 0, false⟩],
      (10, 1)⟩ : TriplingAffineCofactorChart).checked clock29EarlyFiveToSixFamily = true := by decide

private theorem clock29EarlyFiveToSixComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 61) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 5 * v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock29EarlyFiveToSixFamily, one_mul, add_zero, zero_add] using
    triplingAgreement_of_affineCofactorChart hp hW clock29EarlyFiveToSixChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock29EarlyFiveToSevenFamily : TriplingAffineCofactorFamily :=
  ⟨18, 7, 2 ^ 18, 3 ^ 5, 0, 3 ^ 7, 0⟩

private theorem clock29EarlyFiveToSevenChecked :
    (⟨0, 0, [
    ⟨9290160, 15, 0, 3, false, 1, 15, false⟩,
    ⟨979822, 7, 3, 0, true, 11, 3, false⟩,
    ⟨435475, 9, 1, 0, false, 6, 8, false⟩,
    ⟨9289899, 15, 0, 2, true, 8, 14, false⟩],
      (15, 1)⟩ : TriplingAffineCofactorChart).checked clock29EarlyFiveToSevenFamily = true := by decide

theorem triplingPositive_pureFiveToSevenOfSeven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 18 = 7) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 5 * v) ↔ P (3 ^ 7 * v) := by
  simpa only [clock29EarlyFiveToSevenFamily, one_mul, add_zero, zero_add] using
    triplingAgreement_of_affineCofactorChart hp hW clock29EarlyFiveToSevenChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock29EarlySecond79Family : TriplingAffineCofactorFamily :=
  ⟨486, 79, 2 ^ 18, 1, 0, 3 ^ 4, 0⟩

private theorem clock29EarlySecond79Checked :
    (⟨0, 0, [
    ⟨60672, 9, 0, 1, false, 0, 8, false⟩,
    ⟨11057464, 7, 6, 0, false, 5, 3, false⟩,
    ⟨62128080, 19, 0, 3, true, 5, 17, false⟩,
    ⟨485382, 12, 0, 1, true, 15, 8, false⟩],
      (12, 1)⟩ : TriplingAffineCofactorChart).checked clock29EarlySecond79Family = true := by decide

private theorem clock29EarlySecond79Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 79) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 4 * v) := by
  simpa only [clock29EarlySecond79Family, one_mul, add_zero, zero_add] using
    triplingAgreement_of_affineCofactorChart hp hW clock29EarlySecond79Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock29EarlySecond241Family : TriplingAffineCofactorFamily :=
  ⟨1458, 241, 2 ^ 18, 1, 0, 3 ^ 4, 0⟩

private theorem clock29EarlySecond241Checked :
    (⟨0, 0, [
    ⟨61696, 9, 0, 0, false, 0, 8, false⟩,
    ⟨33732280, 7, 7, 0, false, 5, 3, false⟩,
    ⟨63176688, 19, 0, 2, true, 5, 17, false⟩,
    ⟨493570, 12, 0, 0, true, 15, 8, false⟩],
      (12, 1)⟩ : TriplingAffineCofactorChart).checked clock29EarlySecond241Family = true := by decide

private theorem clock29EarlySecond241Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 241) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 4 * v) := by
  simpa only [clock29EarlySecond241Family, one_mul, add_zero, zero_add] using
    triplingAgreement_of_affineCofactorChart hp hW clock29EarlySecond241Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock29EarlySecond727Family : TriplingAffineCofactorFamily :=
  ⟨1458, 727, 2 ^ 22, 1, 0, 3 ^ 4, 0⟩

private theorem clock29EarlySecond727Checked :
    (⟨0, 0, [
    ⟨11911168, 15, 0, 0, false, 0, 14, false⟩,
    ⟨48788143992, 27, 0, 3, true, 3, 15, false⟩,
    ⟨1524629556, 22, 0, 2, true, 21, 16, false⟩,
    ⟨23822346, 16, 0, 1, true, 18, 12, false⟩,
    ⟨1488898, 12, 0, 0, true, 12, 8, false⟩],
      (12, 1)⟩ : TriplingAffineCofactorChart).checked clock29EarlySecond727Family = true := by decide

private theorem clock29EarlySecond727Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 727) (hprice : 2 ^ 22 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (3 ^ 4 * v) := by
  simpa only [clock29EarlySecond727Family, one_mul, add_zero, zero_add] using
    triplingAgreement_of_affineCofactorChart hp hW clock29EarlySecond727Checked hr
      (Nat.mod_one _).symm hprice hbelow

/-- The admissible original base fixes two more ternary digits of the
normalized cofactor, including when the upper phase itself is shallow. -/
theorem triplingUpperCofactorResidue_of_admissibleBase {d D g u v r : ℕ}
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hr : r < 2 * 3 ^ (D + 2)) (hrodd : Odd r)
    (htest : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + g) * r) (3 ^ D)) :
    v % (2 * 3 ^ (D + 2)) = r := by
  let k := (2 ^ d * u) / 9
  have hu : 2 ^ d * u = 1 + 9 * k := by
    dsimp [k]
    rw [← hadm]
    exact (Nat.mod_add_div _ _).symm
  have hprod : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + g) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  have hm : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + g) * v) (3 ^ D) := by
    change (2 ^ d + 2 ^ (d + g) * v) % (3 ^ (D + 2)) = 3 ^ D % (3 ^ (D + 2))
    rw [← hprod, hu, show 3 ^ D * (1 + 9 * k) = 3 ^ D + 3 ^ (D + 2) * k by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left]
  have hcop := ((by decide : Nat.Coprime 3 2).pow_left (D + 2)).pow_right (d + g)
  have hternary := (Nat.ModEq.add_left_cancel' (2 ^ d) (hm.trans htest.symm)).cancel_left_of_coprime hcop
  have hparity : Nat.ModEq 2 v r := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hrodd).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 3).pow_right (D + 2))).mp
    ⟨hparity, hternary⟩
  change v % (2 * 3 ^ (D + 2)) = r % (2 * 3 ^ (D + 2)) at hboth
  rwa [Nat.mod_eq_of_lt hr] at hboth

private theorem clock29EarlySecondSplit {v : ℕ} (hr : v % 162 = 79) :
    v % 486 = 79 ∨ v % 486 = 241 ∨ v % 486 = 403 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 162 ∣ 486)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 486)
  omega

private theorem clock29EarlyTernaryRefinement {v r : ℕ} (hr : v % 486 = r) :
    v % 1458 = r ∨ v % 1458 = r + 486 ∨ v % 1458 = r + 972 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 1458)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 1458)
  omega

private theorem clock29EarlyAvoid {c m n r : ℕ} (hm : n ∣ m) (hr : c % n ≠ r % n) :
    c % m ≠ r := by
  intro he
  have hh := congrArg (fun x : ℕ => x % n) he
  rw [Nat.mod_mod_of_dvd _ hm] at hh
  exact hr hh

private theorem clock29EarlyFourToFive {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v M n r : ℕ} (hv : Odd v) (hr : v % M = r)
    (hnM : n ∣ M) (hn9 : 9 ∣ n) (hn243 : n ∣ 243)
    (ht : (2 + 2048 * r) % 9 = 1 ∧ (2 + 2048 * r) % n ≠ 1 % n ∧
      (2 + 2048 * r) % n ≠ 226 % n)
    (hprice : 2 ^ 12 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 4 * v) ↔ P (3 ^ 5 * v) := by
  let c := 2 + 2048 * v
  have hm : Nat.ModEq n v r := by
    change v % n = r % n
    rw [← Nat.mod_mod_of_dvd v hnM, hr]
  have hc : c % n = (2 + 2048 * r) % n := (hm.mul_left 2048).add_left 2
  have hmod : c % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd c hn9, hc, Nat.mod_mod_of_dvd _ hn9]
    exact ht.1
  have h16 : c % 16 = 2 := by dsimp [c]; omega
  have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have hlight := triplingEvenHelper_weight_of_residues hW he (by omega) (by omega)
    (clock29EarlyAvoid hn243 (by rw [hc]; exact ht.2.1))
    (clock29EarlyAvoid hn243 (by rw [hc]; exact ht.2.2))
  have hlt : c < 2 ^ 12 * v := by
    dsimp [c]
    have := hv.pos
    omega
  exact triplingPositive_nextPure_fromTwo hp (i := 4) (by decide) hv hmod
    (hlight.le.trans_lt (hlt.trans_le (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))) hbelow

def triplingClockTwentyNineEarlyShallowExponent (D : ℕ) : ℕ :=
  if D = 2 then 13 else if D = 3 then 12 else if D ≤ 5 then 10 else
    if D = 6 then 9 else if D ≤ 8 then 7 else if D = 9 then 6 else 5

def triplingClockTwentyNineEarlyShallowPrice (D : ℕ) : ℕ :=
  if D = 2 then 9 * 2 ^ 22 else if D = 3 then 2 ^ 24 else if D = 4 then 2 ^ 23 else
    if D = 5 then 2 ^ 21 else 2 ^ 19

private theorem clock29EarlyBudgetCheck : ∀ D : Fin 11, ∀ d : Fin 9, 2 ≤ D.val →
    (D.val = d.val + 2 ∨ D.val = d.val + 3) →
    3 ^ D.val * triplingClockTwentyNineEarlyShallowPrice D.val ≤ 2 ^ (d.val + 29) := by decide

theorem triplingClockTwentyNineEarlyShallowBudget {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) :
    triplingClockTwentyNineEarlyShallowPrice D * v ≤ 2 ^ d * u := by
  have hcoef := clock29EarlyBudgetCheck ⟨D, by omega⟩ ⟨d, by omega⟩ hlo hphase
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 29) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock29EarlySecondPrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 79) (hprice : 2 ^ 22 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ 4 * v) := by
  rcases clock29EarlySecondSplit hr with hs | hs | hs
  · exact clock29EarlySecond79Comparison hp hW hs
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 18 ≤ 2 ^ 22)).trans hprice) hbelow
  · rcases clock29EarlyTernaryRefinement hs with ht | ht | ht
    · exact clock29EarlySecond241Comparison hp hW ht
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 18 ≤ 2 ^ 22)).trans hprice) hbelow
    · exact clock29EarlySecond727Comparison hp hW ht hprice hbelow
    · exact clock29EarlySecond1213Comparison hp hW ht
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 18 ≤ 2 ^ 22)).trans hprice) hbelow
  · rcases clock29EarlyTernaryRefinement hs with ht | ht | ht
    · exact clock29EarlySecond403Comparison hp hW ht
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 18 ≤ 2 ^ 22)).trans hprice) hbelow
    · exact clock29EarlySecond889Comparison hp hW ht
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 17 ≤ 2 ^ 22)).trans hprice) hbelow
    · exact clock29EarlySecond1375Comparison hp hW ht
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 14 ≤ 2 ^ 22)).trans hprice) hbelow

private theorem clock29EarlyPureComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockTwentyNineEarlyShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (3 ^ (triplingClockTwentyNineEarlyShallowExponent D - 1) * v) := by
  have hr18 : v % 18 = 7 :=
    triplingUpperCofactorResidue (m := 2) (r := 7) hlo (by decide) hshape hv (by decide)
  have hr9 : v % 9 = 7 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 18), hr18]
  have finish (z B : ℕ) (hz : 7 ≤ z) (hb : 2 ^ 18 ≤ B)
      (hcoef : triplingPositiveNineteenWindowPrice z ≤ B) (hbudget : B * v ≤ b)
      (hin : P v ↔ P (3 ^ 5 * v)) : P v ↔ P (3 ^ z * v) :=
    (hin.trans (triplingPositive_pureFiveToSevenOfSeven hp hW hr18
      ((Nat.mul_le_mul_right v hb).trans hbudget) hbelow)).trans
      (triplingPositive_pureWindowFromNineteen hp hW hv (by decide) hz
        (Or.inr ⟨by omega, by omega⟩) ((Nat.mul_le_mul_right v hcoef).trans hbudget) hbelow)
  by_cases h2 : D = 2
  · subst D
    have hd : d = 0 := by omega
    subst d
    have hr : v % 162 = 79 := triplingUpperCofactorResidue_of_admissibleBase (r := 79)
      hshape hadm hv (by decide) (by decide) (by decide)
    have hraw : (9 * 2 ^ 22) * v ≤ b := hprice
    have h4 := clock29EarlySecondPrefix hp hW hr
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 22 ≤ 9 * 2 ^ 22)).trans hraw) hbelow
    have h5 := clock29EarlyFourToFive hp hW (n := 81) hv hr (by decide) (by decide) (by decide)
      (by decide) ((Nat.mul_le_mul_right v (by decide : 2 ^ 12 ≤ 9 * 2 ^ 22)).trans hraw) hbelow
    exact finish 12 (9 * 2 ^ 22) (by decide) (by decide) (by decide) hraw (h4.trans h5)
  by_cases h3 : D = 3
  · subst D
    have hraw : 2 ^ 24 * v ≤ b := hprice
    have hsmall : 2 ^ 12 * v ≤ b := (Nat.mul_le_mul_right v (by decide : 2 ^ 12 ≤ 2 ^ 24)).trans hraw
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · have hr : v % 486 = 439 := triplingUpperCofactorResidue_of_admissibleBase (r := 439)
        hshape hadm hv (by decide) (by decide) (by decide)
      have h4 := clock29EarlyThirdLowerComparison hp hW hr
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 17 ≤ 2 ^ 24)).trans hraw) hbelow
      have h5 := clock29EarlyFourToFive hp hW (n := 81) hv hr (by decide) (by decide) (by decide)
        (by decide) hsmall hbelow
      exact finish 11 (2 ^ 24) (by decide) (by decide) (by decide) hraw (h4.trans h5)
    · have hr : v % 486 = 169 := triplingUpperCofactorResidue_of_admissibleBase (r := 169)
        hshape hadm hv (by decide) (by decide) (by decide)
      have h4 := clock29EarlyThirdUpperComparison hp hW hr hraw hbelow
      have h5 := clock29EarlyFourToFive hp hW (n := 243) hv hr (by decide) (by decide) (by decide)
        (by decide) hsmall hbelow
      exact finish 11 (2 ^ 24) (by decide) (by decide) (by decide) hraw (h4.trans h5)
  have hr162 : v % 162 = 61 :=
    triplingUpperCofactorResidue (m := 4) (r := 61) (by omega) (by decide) hshape hv (by decide)
  have next (B : ℕ) (hcoef : 2 ^ 12 ≤ B) (hbudget : B * v ≤ b) :
      P (3 ^ 4 * v) ↔ P (3 ^ 5 * v) :=
    clock29EarlyFourToFive hp hW (n := 81) hv hr162 (by decide) (by decide) (by decide)
      (by decide) ((Nat.mul_le_mul_right v hcoef).trans hbudget) hbelow
  by_cases h4 : D = 4
  · subst D
    have hraw : 2 ^ 23 * v ≤ b := hprice
    have hentry : P v ↔ P (3 ^ 4 * v) := by
      rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
      · have hfull : v % 1458 = 1195 := triplingUpperCofactorResidue_of_admissibleBase (r := 1195)
          hshape hadm hv (by decide) (by decide) (by decide)
        have hr : v % 486 = 223 := by rw [← Nat.mod_mod_of_dvd v (by decide : 486 ∣ 1458), hfull]
        exact clock29EarlyFourthLowerComparison hp hW hr
          ((Nat.mul_le_mul_right v (by decide : 2 ^ 15 ≤ 2 ^ 23)).trans hraw) hbelow
      · have hfull : v % 1458 = 61 := triplingUpperCofactorResidue_of_admissibleBase (r := 61)
          hshape hadm hv (by decide) (by decide) (by decide)
        have hr : v % 486 = 61 := by rw [← Nat.mod_mod_of_dvd v (by decide : 486 ∣ 1458), hfull]
        exact clock29EarlyFourthUpperComparison hp hW hr hraw hbelow
    exact finish 9 (2 ^ 23) (by decide) (by decide) (by decide) hraw
      (hentry.trans (next (2 ^ 23) (by decide) hraw))
  by_cases hsmall : D ≤ 6
  · have hr : v % 486 = 385 :=
      triplingUpperCofactorResidue (m := 5) (r := 385) (by omega) (by decide) hshape hv (by decide)
    rcases (show D = 5 ∨ D = 6 by omega) with rfl | rfl
    · have hraw : 2 ^ 21 * v ≤ b := hprice
      have hentry := clock29EarlyFifthSixthComparison hp hW hr
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 19 ≤ 2 ^ 21)).trans hraw) hbelow
      exact finish 9 (2 ^ 21) (by decide) (by decide) (by decide) hraw
        (hentry.trans (next (2 ^ 21) (by decide) hraw))
    · have hraw : 2 ^ 19 * v ≤ b := hprice
      have hentry := clock29EarlyFifthSixthComparison hp hW hr hraw hbelow
      exact finish 8 (2 ^ 19) (by decide) (by decide) (by decide) hraw
        (hentry.trans (next (2 ^ 19) (by decide) hraw))
  have hr : v % 4374 = 385 :=
    triplingUpperCofactorResidue (m := 7) (r := 385) (by omega) (by decide) hshape hv (by decide)
  have hraw : 2 ^ 19 * v ≤ b := by
    simpa only [triplingClockTwentyNineEarlyShallowPrice, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right h4, ite_eq_right (show D ≠ 5 by omega)] using hprice
  have hentry := clock29EarlySeventhComparison hp hW hr hraw hbelow
  have hfive := hentry.trans (next (2 ^ 19) (by decide) hraw)
  have hsix := hfive.trans (clock29EarlyFiveToSixComparison hp hW hr162
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 18 ≤ 2 ^ 19)).trans hraw) hbelow)
  rcases (show D = 7 ∨ D = 8 ∨ D = 9 ∨ D = 10 by omega) with rfl | rfl | rfl | rfl
  · exact hsix
  · exact hsix
  · exact hfive
  · exact hentry

theorem triplingClockTwentyNineEarlyShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockTwentyNineEarlyShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (1 + 3 ^ triplingClockTwentyNineEarlyShallowExponent D * v) := by
  have hE : 1 ≤ triplingClockTwentyNineEarlyShallowExponent D := by
    unfold triplingClockTwentyNineEarlyShallowExponent
    split_ifs <;> omega
  have hlabel := triplingRationalBridgePhase hp (X := v) (n := 0)
    (E := triplingClockTwentyNineEarlyShallowExponent D)
    (i := triplingClockTwentyNineEarlyShallowExponent D - 1) hv (by omega)
  have hnormalize : P (1 + 3 ^ triplingClockTwentyNineEarlyShallowExponent D * v) ↔
      P (3 ^ (triplingClockTwentyNineEarlyShallowExponent D - 1) * v) := by
    simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using hlabel
  exact (clock29EarlyPureComparison hp hW hlo hhi hphase hshape hv hadm hprice hbelow).trans hnormalize.symm

private theorem clock29EarlyReference : ∀ D : Fin 11, 2 ≤ D.val →
    TriplingScaledClockReplay D.val 29 0 (triplingClockTwentyNineEarlyShallowExponent D.val) 1 1 := by decide

theorem triplingClockTwentyNineEarlyShallowLanding {D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) :
    shortcutStep^[29] u = 1 + 3 ^ triplingClockTwentyNineEarlyShallowExponent D * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (29 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hland, hodds⟩ := clock29EarlyReference ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (Nat.zero_le D) hx hland hodds

theorem triplingAgreement_of_clockTwentyNineEarlyShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hshape
    omega
  have hleft := (clock29EarlyLabel hp (shortcutFork_halvings d u)).trans
    (clock29EarlyLabel hp (triplingClockTwentyNineEarlyShallowLanding hlo hhi hshape))
  have hcmp := triplingClockTwentyNineEarlyShallowComparison hp hW hlo hhi hphase hshape hv hadm
    (triplingClockTwentyNineEarlyShallowBudget hlo hhi hphase hshape) hbelow
  exact hleft.trans (hcmp.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 29) hphase hshape).symm)

#print axioms triplingUpperCofactorResidue_of_admissibleBase
#print axioms triplingPositive_pureFiveToSevenOfSeven
#print axioms triplingClockTwentyNineEarlyShallowBudget
#print axioms triplingClockTwentyNineEarlyShallowComparison
#print axioms triplingClockTwentyNineEarlyShallowLanding
#print axioms triplingAgreement_of_clockTwentyNineEarlyShallow

end CollatzConjecture
