import Collatz.Ledger.TriplingClockThirtyTwoEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 700

private theorem clock30EarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

def triplingPositiveThirtyFourBase (v : ℕ) : ℕ := 34 + 2 ^ 15 * (3 * v)

/-- The 34/305 references join mixed phases five and six before the
upper reference reaches its cycle. -/
theorem triplingPositive_mixedFiveToSixFromThirtyFour {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b v : ℕ} (hv : Odd v)
    (hmod : triplingPositiveThirtyFourBase v % 9 = 1)
    (hprice : W (triplingPositiveThirtyFourBase v) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 7 * v) ↔ P (2 + 3 ^ 8 * v) := by
  let c := triplingPositiveThirtyFourBase v
  have hq : 9 * c - 1 = 305 + 2 ^ 15 * (27 * v) := by
    have h : 9 * c = 306 + 2 ^ 15 * (27 * v) := by
      dsimp only [c, triplingPositiveThirtyFourBase]
      ring
    rw [h]
    omega
  have hL : shortcutStep^[15] c = 2 + 3 ^ 7 * v := by
    dsimp only [c, triplingPositiveThirtyFourBase]
    rw [shortcutIterate_add_pow, show shortcutStep^[15] 34 = 2 by decide,
      show shortcutSlope 15 34 = 3 ^ 6 by decide]
    ring
  have hR : shortcutStep^[15] (9 * c - 1) = 7 + 3 ^ 9 * v := by
    rw [hq, shortcutIterate_add_pow, show shortcutStep^[15] 305 = 7 by decide,
      show shortcutSlope 15 305 = 3 ^ 6 by decide]
    ring
  have he : Even (7 + 3 ^ 9 * v) := by
    have ho : Odd (3 ^ 9 * v) := ((by decide : Odd (3 : ℕ)).pow).mul hv
    have hm := Nat.odd_iff.mp ho
    exact Nat.even_iff.mpr (by omega)
  have ho : ¬ Even (2 + 3 ^ 8 * v) := by
    have ho : Odd (3 ^ 8 * v) := ((by decide : Odd (3 : ℕ)).pow).mul hv
    have hm := Nat.odd_iff.mp ho
    exact Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
  have hjoin : shortcutStep (7 + 3 ^ 9 * v) = shortcutStep (2 + 3 ^ 8 * v) := by
    have ha : 7 + 3 ^ 9 * v = 3 * (2 + 3 ^ 8 * v) + 1 := by ring
    simpa only [shortcutStep, ite_eq_left he, ite_eq_right ho] using
      congrArg (fun n : ℕ => n / 2) ha
  have hfinal : P (7 + 3 ^ 9 * v) ↔ P (2 + 3 ^ 8 * v) := by
    exact (hp _).trans ((Iff.of_eq (congrArg P hjoin)).trans (hp _).symm)
  exact (clock30EarlyLabel hp hL).symm.trans
    ((hbelow c (by dsimp [c, triplingPositiveThirtyFourBase]; omega) hmod hprice).trans
      ((clock30EarlyLabel hp hR).trans hfinal))

private theorem clock30EarlyAvoid {c m n r : ℕ} (hm : n ∣ m) (hr : c % n ≠ r % n) :
    c % m ≠ r := by
  intro he
  have hh := congrArg (fun x : ℕ => x % n) he
  rw [Nat.mod_mod_of_dvd _ hm] at hh
  exact hr hh

private theorem clock30EarlyEvenPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {a s b v : ℕ} (hv : Odd v) (ha : a % 16 = 2) (hs : 16 ∣ s)
    (h1 : (a + s * v) % 243 ≠ 1) (h17 : (a + s * v) % 243 ≠ 226)
    (hprice : (a + s + 1) * v ≤ b) : W (a + s * v) < W b := by
  let c := a + s * v
  have h16 : c % 16 = 2 := by
    obtain ⟨k, hk⟩ := hs
    dsimp only [c]
    rw [hk, mul_assoc, Nat.add_mul_mod_self_left, ha]
  have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have hlight := triplingEvenHelper_weight_of_residues hW he (by omega) (by omega) h1 h17
  have hsize : c ≤ (a + s) * v := by
    dsimp only [c]
    rw [add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  have hlt := hsize.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (a + s)) hv.pos)
  exact hlight.le.trans_lt (hlt.trans_le (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))

private theorem clock30EarlyMixedFourToSix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v M n r : ℕ} (hv : Odd v) (hr : v % M = r)
    (hnM : n ∣ M) (hn9 : 9 ∣ n) (hn243 : n ∣ 243) (h81M : 81 ∣ M)
    (ht : (2 + 4096 * r) % 9 = 1 ∧ (2 + 4096 * r) % n ≠ 1 % n ∧
      (2 + 4096 * r) % n ≠ 226 % n)
    (ht34 : triplingPositiveThirtyFourBase r % 9 = 1 ∧
      triplingPositiveThirtyFourBase r % 243 ≠ 1 ∧ triplingPositiveThirtyFourBase r % 243 ≠ 226)
    (hprice : 2 ^ 17 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    (P (2 + 3 ^ 6 * v) ↔ P (2 + 3 ^ 7 * v)) ∧
      (P (2 + 3 ^ 7 * v) ↔ P (2 + 3 ^ 8 * v)) := by
  have hm : Nat.ModEq n v r := by
    change v % n = r % n
    rw [← Nat.mod_mod_of_dvd v hnM, hr]
  have hc : (2 + 4096 * v) % n = (2 + 4096 * r) % n := (hm.mul_left 4096).add_left 2
  have hmod : triplingPositiveMixedTwoBase 4 v % 9 = 1 := by
    change (2 + 4096 * v) % 9 = 1
    rw [← Nat.mod_mod_of_dvd (2 + 4096 * v) hn9, hc, Nat.mod_mod_of_dvd _ hn9]
    exact ht.1
  have htwo : W (triplingPositiveMixedTwoBase 4 v) < W b := by
    change W (2 + 4096 * v) < W b
    exact clock30EarlyEvenPrice hW hv (by decide) (by decide)
      (clock30EarlyAvoid hn243 (by rw [hc]; exact ht.2.1))
      (clock30EarlyAvoid hn243 (by rw [hc]; exact ht.2.2))
      ((Nat.mul_le_mul_right v (by decide : 2 + 4096 + 1 ≤ 2 ^ 17)).trans hprice)
  have h81 : Nat.ModEq 81 v r := by
    change v % 81 = r % 81
    rw [← Nat.mod_mod_of_dvd v h81M, hr]
  have h34 : triplingPositiveThirtyFourBase v % 243 = triplingPositiveThirtyFourBase r % 243 := by
    change Nat.ModEq (3 * 81) (34 + 2 ^ 15 * (3 * v)) (34 + 2 ^ 15 * (3 * r))
    exact ((h81.mul_left' 3).mul_left (2 ^ 15)).add_left 34
  have hmod34 : triplingPositiveThirtyFourBase v % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 243), h34, Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 243)]
    exact ht34.1
  have hprice34 : W (triplingPositiveThirtyFourBase v) < W b := by
    have hform : triplingPositiveThirtyFourBase v = 34 + 98304 * v := by
      unfold triplingPositiveThirtyFourBase
      rw [← mul_assoc, show (2 : ℕ) ^ 15 * 3 = 98304 by decide]
    rw [hform]
    exact clock30EarlyEvenPrice hW hv (by decide) (by decide)
      (by rw [← hform, h34]; exact ht34.2.1)
      (by rw [← hform, h34]; exact ht34.2.2)
      ((Nat.mul_le_mul_right v (by decide : 34 + 98304 + 1 ≤ 2 ^ 17)).trans hprice)
  exact ⟨triplingPositive_nextMixedFromTwo hp (i := 4) (by decide) hv hmod htwo hbelow,
    triplingPositive_mixedFiveToSixFromThirtyFour hp hv hmod34 hprice34 hbelow⟩

private def clock30EarlySecondLinkFamily : TriplingAffineCofactorFamily :=
  ⟨162, 161, 2 ^ 18, 3 ^ 8, 2, 3 ^ 9, 2⟩

private theorem clock30EarlySecondLinkChecked :
    (⟨0, 0, [
    ⟨23740435, 15, 0, 0, true, 0, 14, false⟩,
    ⟨35610643, 14, 1, 0, true, 13, 12, false⟩],
      (13, 0)⟩ : TriplingAffineCofactorChart).checked clock30EarlySecondLinkFamily = true := by decide

private theorem clock30EarlySecondLinkComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 161) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 8 * v) ↔ P (2 + 3 ^ 9 * v) := by
  simpa only [clock30EarlySecondLinkFamily, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock30EarlySecondLinkChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock30EarlyThirdLowLinkFamily : TriplingAffineCofactorFamily :=
  ⟨486, 341, 2 ^ 18, 3 ^ 8, 2, 3 ^ 9, 2⟩

private theorem clock30EarlyThirdLowLinkChecked :
    (⟨0, 0, [
    ⟨50282515, 15, 1, 0, true, 0, 14, false⟩,
    ⟨75423763, 14, 2, 0, true, 13, 12, false⟩],
      (13, 0)⟩ : TriplingAffineCofactorChart).checked clock30EarlyThirdLowLinkFamily = true := by decide

private theorem clock30EarlyThirdLowLinkComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 341) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 8 * v) ↔ P (2 + 3 ^ 9 * v) := by
  simpa only [clock30EarlyThirdLowLinkFamily, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock30EarlyThirdLowLinkChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock30EarlyThirdHighLinkFamily : TriplingAffineCofactorFamily :=
  ⟨486, 449, 2 ^ 18, 3 ^ 8, 2, 3 ^ 9, 2⟩

private theorem clock30EarlyThirdHighLinkChecked :
    (⟨0, 0, [
    ⟨66207763, 15, 1, 0, true, 0, 14, false⟩,
    ⟨99311635, 14, 2, 0, true, 13, 12, false⟩],
      (13, 0)⟩ : TriplingAffineCofactorChart).checked clock30EarlyThirdHighLinkFamily = true := by decide

private theorem clock30EarlyThirdHighLinkComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 449) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 8 * v) ↔ P (2 + 3 ^ 9 * v) := by
  simpa only [clock30EarlyThirdHighLinkFamily, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock30EarlyThirdHighLinkChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock30EarlyCommonLinkFamily : TriplingAffineCofactorFamily :=
  ⟨162, 71, 2 ^ 18, 3 ^ 8, 2, 3 ^ 9, 2⟩

private theorem clock30EarlyCommonLinkChecked :
    (⟨0, 0, [
    ⟨10469395, 15, 0, 0, true, 0, 14, false⟩,
    ⟨15704083, 14, 1, 0, true, 13, 12, false⟩],
      (13, 0)⟩ : TriplingAffineCofactorChart).checked clock30EarlyCommonLinkFamily = true := by decide

private theorem clock30EarlyCommonLinkComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 71) (hprice : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 8 * v) ↔ P (2 + 3 ^ 9 * v) := by
  simpa only [clock30EarlyCommonLinkFamily, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock30EarlyCommonLinkChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock30EarlySecond161Family : TriplingAffineCofactorFamily :=
  ⟨486, 161, 2 ^ 19, 1, 0, 3 ^ 6, 2⟩

private theorem clock30EarlySecond161Checked :
    (⟨0, 0, [
    ⟨247296, 10, 0, 1, false, 0, 9, false⟩,
    ⟨45069688, 8, 6, 0, false, 5, 3, false⟩,
    ⟨253231056, 20, 0, 3, true, 5, 17, false⟩,
    ⟨1978374, 13, 0, 1, true, 15, 8, false⟩],
      (12, 0)⟩ : TriplingAffineCofactorChart).checked clock30EarlySecond161Family = true := by decide

private theorem clock30EarlySecond161Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 161) (hprice : 2 ^ 19 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 6 * v) := by
  simpa only [clock30EarlySecond161Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock30EarlySecond161Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock30EarlySecond323Family : TriplingAffineCofactorFamily :=
  ⟨486, 323, 2 ^ 26, 1, 0, 3 ^ 6, 2⟩

private theorem clock30EarlySecond323Checked :
    (⟨0, 0, [
    ⟨496128, 10, 0, 1, false, 0, 9, false⟩,
    ⟨127008678, 18, 0, 1, false, 0, 8, false⟩,
    ⟨35721190, 13, 2, 0, false, 7, 2, false⟩,
    ⟨992250, 11, 0, 4, true, 11, 9, true⟩,
    ⟨248130, 9, 0, 3, false, 7, 5, true⟩,
    ⟨496233, 10, 0, 3, false, 3, 4, false⟩,
    ⟨62022, 7, 0, 1, false, 9, 6, false⟩,
    ⟨248086, 9, 0, 0, false, 0, 2, false⟩,
    ⟨496134, 10, 0, 2, false, 9, 10, false⟩,
    ⟨992259, 11, 0, 2, false, 3, 4, false⟩],
      (10, 0)⟩ : TriplingAffineCofactorChart).checked clock30EarlySecond323Family = true := by decide

private theorem clock30EarlySecond323Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 323) (hprice : 2 ^ 26 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 6 * v) := by
  simpa only [clock30EarlySecond323Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock30EarlySecond323Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock30EarlySecond485Family : TriplingAffineCofactorFamily :=
  ⟨1458, 485, 2 ^ 19, 1, 0, 3 ^ 6, 2⟩

private theorem clock30EarlySecond485Checked :
    (⟨0, 0, [
    ⟨248320, 10, 0, 0, false, 0, 9, false⟩,
    ⟨135768952, 8, 7, 0, false, 5, 3, false⟩,
    ⟨254279664, 20, 0, 2, true, 5, 17, false⟩,
    ⟨1986562, 13, 0, 0, true, 15, 8, false⟩],
      (12, 0)⟩ : TriplingAffineCofactorChart).checked clock30EarlySecond485Family = true := by decide

private theorem clock30EarlySecond485Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 485) (hprice : 2 ^ 19 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 6 * v) := by
  simpa only [clock30EarlySecond485Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock30EarlySecond485Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock30EarlySecond971Family : TriplingAffineCofactorFamily :=
  ⟨1458, 971, 2 ^ 11, 1, 0, 3 ^ 6, 2⟩

private theorem clock30EarlySecond971Checked :
    (⟨0, 0, [
    ⟨497152, 10, 0, 0, false, 0, 9, false⟩,
    ⟨31817718, 16, 0, 3, true, 0, 6, false⟩,
    ⟨497154, 10, 0, 1, true, 9, 3, false⟩,
    ⟨7954452, 14, 0, 2, false, 0, 4, false⟩],
      (13, 0)⟩ : TriplingAffineCofactorChart).checked clock30EarlySecond971Family = true := by decide

private theorem clock30EarlySecond971Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 971) (hprice : 2 ^ 11 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 6 * v) := by
  simpa only [clock30EarlySecond971Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock30EarlySecond971Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock30EarlySecond1457Family : TriplingAffineCofactorFamily :=
  ⟨1458, 1457, 2 ^ 23, 1, 0, 3 ^ 6, 2⟩

private theorem clock30EarlySecond1457Checked :
    (⟨0, 0, [
    ⟨47742976, 16, 0, 0, false, 0, 15, false⟩,
    ⟨195555229560, 28, 0, 3, true, 3, 15, false⟩,
    ⟨6111100980, 23, 0, 2, true, 21, 16, false⟩,
    ⟨95485962, 17, 0, 1, true, 18, 12, false⟩,
    ⟨5967874, 13, 0, 0, true, 12, 8, false⟩],
      (12, 0)⟩ : TriplingAffineCofactorChart).checked clock30EarlySecond1457Family = true := by decide

private theorem clock30EarlySecond1457Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 1457) (hprice : 2 ^ 23 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 6 * v) := by
  simpa only [clock30EarlySecond1457Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock30EarlySecond1457Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock30EarlyThirdLowerFamily : TriplingAffineCofactorFamily :=
  ⟨486, 341, 2 ^ 17, 1, 0, 3 ^ 6, 2⟩

private theorem clock30EarlyThirdLowerChecked :
    (⟨0, 0, [
    ⟨67043304, 17, 0, 2, false, 0, 16, false⟩,
    ⟨23864536, 6, 6, 0, true, 16, 5, false⟩,
    ⟨67042998, 17, 0, 3, false, 3, 14, false⟩,
    ⟨12570562, 13, 1, 0, false, 4, 0, false⟩,
    ⟨9427915, 11, 2, 0, false, 13, 11, false⟩,
    ⟨8380368, 14, 0, 3, true, 9, 12, false⟩,
    ⟨16760952, 15, 0, 3, false, 5, 6, false⟩,
    ⟨25141420, 14, 1, 0, false, 13, 12, false⟩,
    ⟨67043784, 17, 0, 1, true, 12, 15, false⟩],
      (16, 0)⟩ : TriplingAffineCofactorChart).checked clock30EarlyThirdLowerFamily = true := by decide

private theorem clock30EarlyThirdLowerComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 341) (hprice : 2 ^ 17 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 6 * v) := by
  simpa only [clock30EarlyThirdLowerFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock30EarlyThirdLowerChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock30EarlyThirdUpper449Family : TriplingAffineCofactorFamily :=
  ⟨972, 449, 2 ^ 26, 1, 0, 3 ^ 4, 2⟩

private theorem clock30EarlyThirdUpper449Checked :
    (⟨0, 0, [
    ⟨1412431452, 22, 0, 3, false, 0, 20, false⟩,
    ⟨353107602, 20, 0, 2, false, 15, 13, false⟩,
    ⟨689661, 11, 0, 3, true, 20, 11, true⟩],
      (9, 0)⟩ : TriplingAffineCofactorChart).checked clock30EarlyThirdUpper449Family = true := by decide

private theorem clock30EarlyThirdUpper449Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 449) (hprice : 2 ^ 26 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 4 * v) := by
  simpa only [clock30EarlyThirdUpper449Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock30EarlyThirdUpper449Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock30EarlyThirdUpper935Family : TriplingAffineCofactorFamily :=
  ⟨972, 935, 2 ^ 25, 1, 0, 3 ^ 4, 2⟩

private theorem clock30EarlyThirdUpper935Checked :
    (⟨0, 0, [
    ⟨89757, 7, 0, 2, false, 0, 5, true⟩,
    ⟨179505, 8, 0, 2, false, 2, 3, true⟩,
    ⟨89748, 7, 0, 4, true, 8, 7, true⟩,
    ⟨5616, 3, 0, 3, false, 4, 0, true⟩,
    ⟨22446, 5, 0, 2, false, 0, 2, true⟩,
    ⟨718092, 10, 0, 3, false, 3, 8, true⟩],
      (8, 0)⟩ : TriplingAffineCofactorChart).checked clock30EarlyThirdUpper935Family = true := by decide

private theorem clock30EarlyThirdUpper935Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 935) (hprice : 2 ^ 25 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 4 * v) := by
  simpa only [clock30EarlyThirdUpper935Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock30EarlyThirdUpper935Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock30EarlyThirdUpperEndFamily : TriplingAffineCofactorFamily :=
  ⟨486, 449, 2 ^ 14, 3 ^ 4, 2, 3 ^ 6, 2⟩

private theorem clock30EarlyThirdUpperEndChecked :
    (⟨0, 0, [
    ⟨1379352, 11, 0, 1, false, 0, 10, false⟩,
    ⟨5517406, 13, 0, 0, false, 0, 2, false⟩,
    ⟨581914, 5, 3, 0, true, 11, 3, false⟩,
    ⟨11034657, 14, 0, 3, false, 4, 13, false⟩,
    ⟨5517345, 13, 0, 1, false, 10, 9, false⟩,
    ⟨3103507, 9, 2, 0, false, 8, 4, false⟩],
      (8, 0)⟩ : TriplingAffineCofactorChart).checked clock30EarlyThirdUpperEndFamily = true := by decide

private theorem clock30EarlyThirdUpperEndComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 449) (hprice : 2 ^ 14 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 4 * v) ↔ P (2 + 3 ^ 6 * v) := by
  simpa only [clock30EarlyThirdUpperEndFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock30EarlyThirdUpperEndChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock30EarlyFourthFamily : TriplingAffineCofactorFamily :=
  ⟨162, 71, 2 ^ 23, 1, 0, 3 ^ 6, 2⟩

private theorem clock30EarlyFourthChecked :
    (⟨0, 0, [
    ⟨40905, 7, 0, 4, true, 0, 6, true⟩,
    ⟨10233, 5, 0, 3, false, 2, 0, true⟩,
    ⟨40914, 7, 0, 2, false, 0, 2, false⟩,
    ⟨163650, 9, 0, 1, false, 0, 2, false⟩,
    ⟨654408, 11, 0, 2, false, 9, 11, false⟩,
    ⟨2617626, 13, 0, 1, false, 0, 2, false⟩,
    ⟨92026, 5, 2, 0, true, 11, 3, false⟩,
    ⟨1308726, 12, 0, 2, false, 4, 11, false⟩,
    ⟨2617443, 13, 0, 2, false, 3, 4, false⟩,
    ⟨490771, 9, 1, 0, false, 8, 4, false⟩],
      (8, 0)⟩ : TriplingAffineCofactorChart).checked clock30EarlyFourthFamily = true := by decide

private theorem clock30EarlyFourthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 71) (hprice : 2 ^ 23 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 6 * v) := by
  simpa only [clock30EarlyFourthFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock30EarlyFourthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock30EarlyFifthSixthFamily : TriplingAffineCofactorFamily :=
  ⟨486, 71, 2 ^ 20, 1, 0, 3 ^ 6, 2⟩

private theorem clock30EarlyFifthSixthChecked :
    (⟨0, 0, [
    ⟨109056, 10, 0, 1, false, 0, 9, false⟩,
    ⟨41877478, 17, 1, 0, true, 4, 11, false⟩,
    ⟨59626342, 8, 7, 0, false, 14, 5, false⟩,
    ⟨893386368, 23, 0, 3, true, 7, 22, false⟩,
    ⟨1744911, 14, 0, 2, true, 20, 11, false⟩],
      (13, 0)⟩ : TriplingAffineCofactorChart).checked clock30EarlyFifthSixthFamily = true := by decide

private theorem clock30EarlyFifthSixthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 71) (hprice : 2 ^ 20 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 6 * v) := by
  simpa only [clock30EarlyFifthSixthFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock30EarlyFifthSixthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock30EarlySeventhFamily : TriplingAffineCofactorFamily :=
  ⟨4374, 3473, 2 ^ 20, 1, 0, 3 ^ 6, 2⟩

private theorem clock30EarlySeventhChecked :
    (⟨0, 0, [
    ⟨1778176, 10, 1, 0, false, 0, 9, false⟩,
    ⟨2048458726, 17, 3, 0, true, 4, 11, false⟩,
    ⟨2916653158, 8, 9, 0, false, 14, 5, false⟩,
    ⟨4855605888, 23, 0, 1, true, 7, 22, false⟩,
    ⟨9483607, 14, 0, 0, true, 20, 11, false⟩],
      (13, 0)⟩ : TriplingAffineCofactorChart).checked clock30EarlySeventhFamily = true := by decide

private theorem clock30EarlySeventhComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 3473) (hprice : 2 ^ 20 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 6 * v) := by
  simpa only [clock30EarlySeventhFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock30EarlySeventhChecked hr
      (Nat.mod_one _).symm hprice hbelow

private theorem clock30EarlyLowResidue {d D u v r : ℕ}
    (hshape : 3 ^ D * u = 1 + 2 ^ 30 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hr : r < 2 * 3 ^ (D + 2)) (hrodd : Odd r)
    (hcop : Nat.Coprime (3 ^ (D + 2)) (2 ^ (d + 30))) (hcop₂ : Nat.Coprime 2 (3 ^ (D + 2)))
    (htest : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 30) * r) (3 ^ D)) :
    v % (2 * 3 ^ (D + 2)) = r := by
  let k := (2 ^ d * u) / 9
  have hu : 2 ^ d * u = 1 + 9 * k := by
    dsimp [k]
    rw [← hadm]
    exact (Nat.mod_add_div _ _).symm
  have hprod : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 30) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  have hm : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 30) * v) (3 ^ D) := by
    change (2 ^ d + 2 ^ (d + 30) * v) % (3 ^ (D + 2)) = 3 ^ D % (3 ^ (D + 2))
    rw [← hprod, hu, show 3 ^ D * (1 + 9 * k) = 3 ^ D + 3 ^ (D + 2) * k by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left]
  have hternary := (Nat.ModEq.add_left_cancel' (2 ^ d) (hm.trans htest.symm)).cancel_left_of_coprime hcop
  have hparity : Nat.ModEq 2 v r := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hrodd).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop₂).mp ⟨hparity, hternary⟩
  change v % (2 * 3 ^ (D + 2)) = r % (2 * 3 ^ (D + 2)) at hboth
  rwa [Nat.mod_eq_of_lt hr] at hboth

private theorem clock30EarlySecondSplit {v : ℕ} (hr : v % 162 = 161) :
    v % 486 = 161 ∨ v % 486 = 323 ∨ v % 486 = 485 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 162 ∣ 486)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 486)
  omega

private theorem clock30EarlySecond485Split {v : ℕ} (hr : v % 486 = 485) :
    v % 1458 = 485 ∨ v % 1458 = 971 ∨ v % 1458 = 1457 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 1458)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 1458)
  omega

private theorem clock30EarlyThirdUpperSplit {v : ℕ} (hr : v % 486 = 449) :
    v % 972 = 449 ∨ v % 972 = 935 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 972)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 972)
  omega

def triplingClockThirtyEarlyShallowExponent (D : ℕ) : ℕ :=
  if D = 2 then 14 else if D = 3 then 13 else if D ≤ 5 then 11 else
    if D = 6 then 10 else if D ≤ 8 then 8 else if D = 9 then 7 else 6

def triplingClockThirtyEarlyShallowPrice (d D : ℕ) : ℕ :=
  if D = 2 then 2 ^ 26 else if D = 3 then (if d = 0 then 2 ^ 25 else 2 ^ 26) else
    if D = 4 then 2 ^ 23 else if D = 5 then 2 ^ 21 else 2 ^ 20

private theorem clock30EarlyBudgetCheck : ∀ D : Fin 11, ∀ d : Fin 9, 2 ≤ D.val →
    (D.val = d.val + 2 ∨ D.val = d.val + 3) →
    3 ^ D.val * triplingClockThirtyEarlyShallowPrice d.val D.val ≤ 2 ^ (d.val + 30) := by decide

theorem triplingClockThirtyEarlyShallowBudget {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 30 * v) :
    triplingClockThirtyEarlyShallowPrice d D * v ≤ 2 ^ d * u := by
  have hcoef := clock30EarlyBudgetCheck ⟨D, by omega⟩ ⟨d, by omega⟩ hlo hphase
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 30) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock30EarlySecondPrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 161) (hprice : 2 ^ 26 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 3 ^ 6 * v) := by
  rcases clock30EarlySecondSplit hr with hs | hs | hs
  · exact clock30EarlySecond161Comparison hp hW hs
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 19 ≤ 2 ^ 26)).trans hprice) hbelow
  · exact clock30EarlySecond323Comparison hp hW hs hprice hbelow
  · rcases clock30EarlySecond485Split hs with ht | ht | ht
    · exact clock30EarlySecond485Comparison hp hW ht
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 19 ≤ 2 ^ 26)).trans hprice) hbelow
    · exact clock30EarlySecond971Comparison hp hW ht
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 11 ≤ 2 ^ 26)).trans hprice) hbelow
    · exact clock30EarlySecond1457Comparison hp hW ht
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 23 ≤ 2 ^ 26)).trans hprice) hbelow

private theorem clock30EarlyThirdHighPrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 449) (hprice : 2 ^ 26 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 3 ^ 6 * v) := by
  have h2 : P v ↔ P (2 + 3 ^ 4 * v) := by
    rcases clock30EarlyThirdUpperSplit hr with hs | hs
    · exact clock30EarlyThirdUpper449Comparison hp hW hs hprice hbelow
    · exact clock30EarlyThirdUpper935Comparison hp hW hs
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 25 ≤ 2 ^ 26)).trans hprice) hbelow
  exact h2.trans (clock30EarlyThirdUpperEndComparison hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 14 ≤ 2 ^ 26)).trans hprice) hbelow)

theorem triplingClockThirtyEarlyShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 30 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockThirtyEarlyShallowPrice d D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + 3 ^ triplingClockThirtyEarlyShallowExponent D * v) := by
  have finish (z B : ℕ) (hz : 7 ≤ z) (hcoef : triplingPositiveNineteenMixedWindowPrice z ≤ B)
      (hbudget : B * v ≤ b) (hentry : P (2 + 3 ^ 8 * v) ↔ P (2 + 3 ^ 9 * v))
      (hin : P v ↔ P (2 + 3 ^ 8 * v)) : P v ↔ P (2 + 3 ^ (z + 2) * v) :=
    hin.trans (hentry.trans (triplingPositive_mixedWindowFromNineteen hp hW hv (by decide) hz
      (Or.inl (by decide : 7 ≤ 7)) ((Nat.mul_le_mul_right v hcoef).trans hbudget) hbelow))
  by_cases h2 : D = 2
  · subst D
    have hd : d = 0 := by omega
    subst d
    have hr : v % 162 = 161 := clock30EarlyLowResidue (r := 161) hshape hadm hv
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hraw : 2 ^ 26 * v ≤ b := hprice
    have h4 := clock30EarlySecondPrefix hp hW hr hraw hbelow
    obtain ⟨h5, h6⟩ := clock30EarlyMixedFourToSix hp hW (n := 81) hv hr
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 17 ≤ 2 ^ 26)).trans hraw) hbelow
    exact finish 12 (2 ^ 26) (by decide) (by decide) hraw
      (clock30EarlySecondLinkComparison hp hW hr
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 18 ≤ 2 ^ 26)).trans hraw) hbelow)
      (h4.trans (h5.trans h6))
  by_cases h3 : D = 3
  · subst D
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · have hr : v % 486 = 341 := clock30EarlyLowResidue (r := 341) hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      have hraw : 2 ^ 25 * v ≤ b := hprice
      have h4 := clock30EarlyThirdLowerComparison hp hW hr
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 17 ≤ 2 ^ 25)).trans hraw) hbelow
      obtain ⟨h5, h6⟩ := clock30EarlyMixedFourToSix hp hW (n := 81) hv hr
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 17 ≤ 2 ^ 25)).trans hraw) hbelow
      exact finish 11 (2 ^ 25) (by decide) (by decide) hraw
        (clock30EarlyThirdLowLinkComparison hp hW hr
          ((Nat.mul_le_mul_right v (by decide : 2 ^ 18 ≤ 2 ^ 25)).trans hraw) hbelow)
        (h4.trans (h5.trans h6))
    · have hr : v % 486 = 449 := clock30EarlyLowResidue (r := 449) hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      have hraw : 2 ^ 26 * v ≤ b := hprice
      have h4 := clock30EarlyThirdHighPrefix hp hW hr hraw hbelow
      obtain ⟨h5, h6⟩ := clock30EarlyMixedFourToSix hp hW (n := 243) hv hr
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 17 ≤ 2 ^ 26)).trans hraw) hbelow
      exact finish 11 (2 ^ 26) (by decide) (by decide) hraw
        (clock30EarlyThirdHighLinkComparison hp hW hr
          ((Nat.mul_le_mul_right v (by decide : 2 ^ 18 ≤ 2 ^ 26)).trans hraw) hbelow)
        (h4.trans (h5.trans h6))
  have hr162 : v % 162 = 71 :=
    triplingUpperCofactorResidue (m := 4) (r := 71) (by omega) (by decide) hshape hv (by decide)
  have advance (B : ℕ) (hcoef : 2 ^ 17 ≤ B) (hbudget : B * v ≤ b) :=
    clock30EarlyMixedFourToSix hp hW (n := 81) hv hr162
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ((Nat.mul_le_mul_right v hcoef).trans hbudget) hbelow
  by_cases h4 : D = 4
  · subst D
    have hraw : 2 ^ 23 * v ≤ b := hprice
    have h4 := clock30EarlyFourthComparison hp hW hr162 hraw hbelow
    obtain ⟨h5, h6⟩ := advance (2 ^ 23) (by decide) hraw
    exact finish 9 (2 ^ 23) (by decide) (by decide) hraw
      (clock30EarlyCommonLinkComparison hp hW hr162
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 18 ≤ 2 ^ 23)).trans hraw) hbelow)
      (h4.trans (h5.trans h6))
  by_cases hsmall : D ≤ 6
  · have hr486 : v % 486 = 71 :=
      triplingUpperCofactorResidue (m := 5) (r := 71) (by omega) (by decide) hshape hv (by decide)
    rcases (show D = 5 ∨ D = 6 by omega) with rfl | rfl
    · have hraw : 2 ^ 21 * v ≤ b := hprice
      have h4 := clock30EarlyFifthSixthComparison hp hW hr486
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 20 ≤ 2 ^ 21)).trans hraw) hbelow
      obtain ⟨h5, h6⟩ := advance (2 ^ 21) (by decide) hraw
      exact finish 9 (2 ^ 21) (by decide) (by decide) hraw
        (clock30EarlyCommonLinkComparison hp hW hr162
          ((Nat.mul_le_mul_right v (by decide : 2 ^ 18 ≤ 2 ^ 21)).trans hraw) hbelow)
        (h4.trans (h5.trans h6))
    · have hraw : 2 ^ 20 * v ≤ b := hprice
      have h4 := clock30EarlyFifthSixthComparison hp hW hr486 hraw hbelow
      obtain ⟨h5, h6⟩ := advance (2 ^ 20) (by decide) hraw
      exact finish 8 (2 ^ 20) (by decide) (by decide) hraw
        (clock30EarlyCommonLinkComparison hp hW hr162
          ((Nat.mul_le_mul_right v (by decide : 2 ^ 18 ≤ 2 ^ 20)).trans hraw) hbelow)
        (h4.trans (h5.trans h6))
  have hr : v % 4374 = 3473 :=
    triplingUpperCofactorResidue (m := 7) (r := 3473) (by omega) (by decide) hshape hv (by decide)
  have hraw : 2 ^ 20 * v ≤ b := by
    simpa only [triplingClockThirtyEarlyShallowPrice, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right h4, ite_eq_right (show D ≠ 5 by omega)] using hprice
  have hfirst := clock30EarlySeventhComparison hp hW hr hraw hbelow
  obtain ⟨h5, h6⟩ := advance (2 ^ 20) (by decide) hraw
  rcases (show D = 7 ∨ D = 8 ∨ D = 9 ∨ D = 10 by omega) with rfl | rfl | rfl | rfl
  · exact hfirst.trans (h5.trans h6)
  · exact hfirst.trans (h5.trans h6)
  · exact hfirst.trans h5
  · exact hfirst

private theorem clock30EarlyReference : ∀ D : Fin 11, 2 ≤ D.val →
    TriplingScaledClockReplay D.val 30 0 (triplingClockThirtyEarlyShallowExponent D.val) 2 1 := by decide

theorem triplingClockThirtyEarlyShallowLanding {D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hshape : 3 ^ D * u = 1 + 2 ^ 30 * v) :
    shortcutStep^[30] u = 2 + 3 ^ triplingClockThirtyEarlyShallowExponent D * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (30 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hland, hodds⟩ := clock30EarlyReference ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (Nat.zero_le D) hx hland hodds

theorem triplingAgreement_of_clockThirtyEarlyShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 30 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hshape
    omega
  have hleft := (clock30EarlyLabel hp (shortcutFork_halvings d u)).trans
    (clock30EarlyLabel hp (triplingClockThirtyEarlyShallowLanding hlo hhi hshape))
  have hcmp := triplingClockThirtyEarlyShallowComparison hp hW hlo hhi hphase hshape hv hadm
    (triplingClockThirtyEarlyShallowBudget hlo hhi hphase hshape) hbelow
  exact hleft.trans (hcmp.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 30) hphase hshape).symm)

#print axioms triplingPositive_mixedFiveToSixFromThirtyFour
#print axioms triplingClockThirtyEarlyShallowBudget
#print axioms triplingClockThirtyEarlyShallowComparison
#print axioms triplingClockThirtyEarlyShallowLanding
#print axioms triplingAgreement_of_clockThirtyEarlyShallow

end CollatzConjecture
