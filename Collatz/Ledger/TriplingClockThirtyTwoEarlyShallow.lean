import Collatz.Ledger.TriplingClockThirtyFourEarlyShallow
import Collatz.Ledger.TriplingClockThirtyThreeShallowMiddle

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 700

private theorem clock32EarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock32EarlyAvoid {c m n r : ℕ} (hm : n ∣ m) (hr : c % n ≠ r % n) :
    c % m ≠ r := by
  intro he
  have hh := congrArg (fun x : ℕ => x % n) he
  rw [Nat.mod_mod_of_dvd _ hm] at hh
  exact hr hh

def triplingPositiveMixedTwoBase (i v : ℕ) : ℕ := 2 + 2 ^ (2 * i + 4) * v

/-- The 2/17 references advance mixed phases. At index two both references
are still at 2, which lets the comparison use eight steps. -/
theorem triplingPositive_nextMixedFromTwo {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b v i : ℕ} (hi : 2 ≤ i) (hv : Odd v)
    (hmod : triplingPositiveMixedTwoBase i v % 9 = 1)
    (hprice : W (triplingPositiveMixedTwoBase i v) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ (i + 2) * v) ↔ P (2 + 3 ^ (i + 3) * v) := by
  by_cases h2 : i = 2
  · subst i
    let c := triplingPositiveMixedTwoBase 2 v
    have hq : 9 * c - 1 = 17 + 2 ^ 8 * (9 * v) := by
      have h : 9 * c = 18 + 2 ^ 8 * (9 * v) := by
        change 9 * (2 + 2 ^ 8 * v) = 18 + 2 ^ 8 * (9 * v)
        ring
      rw [h]
      omega
    have hL : shortcutStep^[8] c = 2 + 3 ^ 4 * v := by
      change shortcutStep^[8] (2 + 2 ^ 8 * v) = 2 + 3 ^ 4 * v
      rw [shortcutIterate_add_pow, show shortcutStep^[8] 2 = 2 by decide,
        show shortcutSlope 8 2 = 3 ^ 4 by decide]
    have hR : shortcutStep^[8] (9 * c - 1) = 2 + 3 ^ 5 * v := by
      rw [hq, shortcutIterate_add_pow, show shortcutStep^[8] 17 = 2 by decide,
        show shortcutSlope 8 17 = 3 ^ 3 by decide]
      ring
    have hpaid := hbelow c (by dsimp [c, triplingPositiveMixedTwoBase]; omega) hmod hprice
    exact (clock32EarlyLabel hp hL).symm.trans (hpaid.trans (clock32EarlyLabel hp hR))
  have h := triplingPositive_mixedAnchorBridge hp (A := 2) (H := 2 * i + 4) (m := 0)
    (l := 1) (r := 9) (ol := 0) (or := 3) (kl := i + 1) (kr := i - 3)
    (il := i) (ir := i + 1) (el := 1) (er := 1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by simpa only [pow_zero, one_mul, triplingPositiveMixedTwoBase] using hmod)
    (by simpa only [pow_zero, one_mul, triplingPositiveMixedTwoBase] using hprice) hbelow
  simpa only [triplingMixedPhaseLabel, one_ne_zero, ite_false, show i + 1 + 2 = i + 3 by omega] using h

private theorem clock32EarlyMixedTwoOnResidue {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v i M n r : ℕ} (hi : 2 ≤ i) (hv : Odd v) (hr : v % M = r)
    (hnM : n ∣ M) (hn9 : 9 ∣ n) (hn243 : n ∣ 243)
    (ht : triplingPositiveMixedTwoBase i r % 9 = 1 ∧
      triplingPositiveMixedTwoBase i r % n ≠ 1 % n ∧
      triplingPositiveMixedTwoBase i r % n ≠ 226 % n)
    (hprice : (3 + 2 ^ (2 * i + 4)) * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ (i + 2) * v) ↔ P (2 + 3 ^ (i + 3) * v) := by
  let c := triplingPositiveMixedTwoBase i v
  have hm : Nat.ModEq n v r := by
    change v % n = r % n
    rw [← Nat.mod_mod_of_dvd v hnM, hr]
  have hc : c % n = triplingPositiveMixedTwoBase i r % n := (hm.mul_left (2 ^ (2 * i + 4))).add_left 2
  have hmod : c % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd c hn9, hc, Nat.mod_mod_of_dvd _ hn9]
    exact ht.1
  have h16 : c % 16 = 2 := by
    obtain ⟨k, hk⟩ :=
      (show 16 ∣ (2 : ℕ) ^ (2 * i + 4) from Nat.pow_dvd_pow 2 (by omega : 4 ≤ 2 * i + 4))
    dsimp only [c, triplingPositiveMixedTwoBase]
    rw [hk, mul_assoc, Nat.add_mul_mod_self_left]
  have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have hlight := triplingEvenHelper_weight_of_residues hW he (by omega) (by omega)
    (clock32EarlyAvoid hn243 (by rw [hc]; exact ht.2.1))
    (clock32EarlyAvoid hn243 (by rw [hc]; exact ht.2.2))
  have hsize : c ≤ (2 + 2 ^ (2 * i + 4)) * v := by
    dsimp only [c, triplingPositiveMixedTwoBase]
    rw [add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  have hlt := hsize.trans_lt
    (Nat.mul_lt_mul_of_pos_right (by omega : 2 + 2 ^ (2 * i + 4) < 3 + 2 ^ (2 * i + 4)) hv.pos)
  exact triplingPositive_nextMixedFromTwo hp hi hv hmod
    (hlight.le.trans_lt (hlt.trans_le (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))) hbelow

private theorem clock32EarlyDyadicValue {v M r q s : ℕ}
    (hr : v % M = r) (hq : 4096 * r = 20 + 27 * q) (hs : 4096 * M = 27 * s) :
    (4096 * v - 20) / 27 = q + s * (v / M) := by
  have hv' : v = r + M * (v / M) := by rw [← hr]; exact (Nat.mod_add_div _ _).symm
  have hform : 4096 * v = 20 + 27 * (q + s * (v / M)) := by
    nth_rw 1 [hv']
    rw [mul_add, ← mul_assoc, hq, hs]
    ring
  rw [hform, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide : 0 < 27)]

private theorem clock32EarlyDyadicExclusions {v M r q s n : ℕ}
    (hr : v % M = r) (hq : 4096 * r = 20 + 27 * q) (hs : 4096 * M = 27 * s)
    (hn : n ∣ 243) (hd : n ∣ s) (h1 : q % n ≠ 1 % n) (h17 : q % n ≠ 226 % n) :
    ((4096 * v - 20) / 27) % 243 ≠ 1 ∧ ((4096 * v - 20) / 27) % 243 ≠ 226 := by
  obtain ⟨k, hk⟩ := hd
  have hm : ((4096 * v - 20) / 27) % n = q % n := by
    rw [clock32EarlyDyadicValue hr hq hs, hk, mul_assoc, Nat.add_mul_mod_self_left]
  exact ⟨clock32EarlyAvoid hn (by rw [hm]; exact h1), clock32EarlyAvoid hn (by rw [hm]; exact h17)⟩

private theorem clock32EarlyDyadicEntry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 486 = 443)
    (hdguard : ((4096 * v - 20) / 27) % 243 ≠ 1 ∧ ((4096 * v - 20) / 27) % 243 ≠ 226)
    (hprice : 2 ^ 8 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + 27 * v) := by
  let c := 32 * v
  let d := (4096 * v - 20) / 27
  have hd : d = 67204 + 73728 * (v / 486) :=
    clock32EarlyDyadicValue hr (by decide) (by decide)
  have hdEq : 27 * d + 20 = 4096 * v := by
    have hv' : v = 443 + 486 * (v / 486) := by
      rw [← hr]
      exact (Nat.mod_add_div _ _).symm
    rw [hd]
    nth_rw 2 [hv']
    ring
  have hdMod : d % 9 = 1 := by rw [hd]; omega
  have hd16 : d % 16 = 4 := by rw [hd]; omega
  have hdEven : d % 2 = 0 := by rw [← Nat.mod_mod_of_dvd d (by decide : 2 ∣ 16), hd16]
  have hdLight := triplingEvenHelper_weight_of_residues hW hdEven (by omega) (by omega) hdguard.1 hdguard.2
  have h64 : c % 64 = 32 := by
    obtain ⟨k, hk⟩ := hv
    dsimp only [c]
    rw [hk]
    omega
  have h16 : c % 16 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 16 ∣ 64), h64]
  have h4 : c % 4 ≠ 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16), h16]; decide
  have h243 : c % 243 = 82 := by
    have h : v % 243 = 200 := by
      rw [← Nat.mod_mod_of_dvd v (by decide : 243 ∣ 486), hr]
    dsimp only [c]
    rw [Nat.mul_mod, h]
  have avoid (m r : ℕ) (hm : 64 ∣ m) (hneq : r % 64 ≠ 32) : c % m ≠ r :=
    clock32EarlyAvoid hm (by rw [h64]; exact Ne.symm hneq)
  have c1 := clock32EarlyAvoid (c := c) (r := 1) (by decide : 243 ∣ 4782969) (by rw [h243]; decide)
  have c17 := clock32EarlyAvoid (c := c) (r := 4782952) (by decide : 243 ∣ 4782969) (by rw [h243]; decide)
  have hcLight : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, avoid 8192 2031 (by decide) (by decide), h16, c1, c17,
      avoid 1099511627776 1099511627759 (by decide) (by decide),
      avoid 1099511627776 1099511627768 (by decide) (by decide),
      avoid 1099511627776 1099511627775 (by decide) (by decide),
      avoid 1099511627776 0 (by decide) (by decide), zero_ne_one, ite_false, one_mul]
  have hcPrice : W c < W b := by
    have hlt : c < 2 ^ 8 * v := Nat.mul_lt_mul_of_pos_right (by decide : 32 < 2 ^ 8) hv.pos
    exact (hW.2.2 c hcLight (Or.inl h4) (avoid 262144 194543 (by decide) (by decide))).trans_lt
      (hlt.trans_le (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))
  have hdPrice : W d < W b := by
    have hlt : d < 2 ^ 8 * v := by
      have hpos := hv.pos
      norm_num
      omega
    exact hdLight.le.trans_lt (hlt.trans_le (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))
  have hpair := triplingPositive_of_dyadicRationalPair hp (k := 5) hdEq hdMod hcPrice hdPrice hbelow
  have hphase := triplingRationalBridgePhase hp (n := 5) (E := 0) (i := 1) hv (by decide)
  exact hpair.trans (by
    simpa only [pow_zero, one_mul, show (5 : ℕ) % 2 = 1 by decide, one_ne_zero, ite_false,
      triplingMixedPhaseLabel, show (3 : ℕ) ^ (1 + 2) = 27 by decide] using hphase)

private def clock32EarlySecond1397Family : TriplingAffineCofactorFamily :=
  ⟨1458, 1397, 2 ^ 28, 1, 0, 3 ^ 7, 2⟩

private theorem clock32EarlySecond1397Checked :
    (⟨0, 0, [
    ⟨44704, 6, 0, 0, false, 0, 5, false⟩,
    ⟨5722086, 13, 0, 1, false, 0, 7, false⟩,
    ⟨178813, 8, 0, 0, false, 11, 6, true⟩,
    ⟨5722002, 13, 0, 4, true, 2, 7, true⟩,
    ⟨1430550, 11, 0, 2, false, 7, 5, false⟩,
    ⟨2861091, 12, 0, 2, false, 3, 4, false⟩,
    ⟨22888494, 15, 0, 4, false, 9, 12, true⟩,
    ⟨45776916, 16, 0, 2, false, 8, 9, false⟩],
      (15, 0)⟩ : TriplingAffineCofactorChart).checked clock32EarlySecond1397Family = true := by decide

private theorem clock32EarlySecond1397Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 1397) (hprice : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 7 * v) := by
  simpa only [clock32EarlySecond1397Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlySecond1397Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock32EarlySecond263Family : TriplingAffineCofactorFamily :=
  ⟨486, 263, 2 ^ 28, 1, 0, 3 ^ 7, 2⟩

private theorem clock32EarlySecond263Checked :
    (⟨0, 0, [
    ⟨103415808, 18, 0, 1, false, 0, 17, false⟩,
    ⟨13237223337, 25, 0, 3, false, 0, 7, false⟩,
    ⟨26474446548, 26, 0, 2, false, 8, 9, false⟩,
    ⟨827325846, 21, 0, 3, false, 24, 19, false⟩,
    ⟨3231738, 13, 0, 4, true, 14, 6, true⟩,
    ⟨808002, 11, 0, 3, false, 7, 5, true⟩,
    ⟨1615977, 12, 0, 3, false, 3, 4, false⟩,
    ⟨201990, 9, 0, 1, false, 9, 6, false⟩,
    ⟨1615878, 12, 0, 2, false, 8, 11, false⟩,
    ⟨3231747, 13, 0, 2, false, 3, 4, false⟩],
      (12, 0)⟩ : TriplingAffineCofactorChart).checked clock32EarlySecond263Family = true := by decide

private theorem clock32EarlySecond263Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 263) (hprice : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 7 * v) := by
  simpa only [clock32EarlySecond263Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlySecond263Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock32EarlySecond101Family : TriplingAffineCofactorFamily :=
  ⟨486, 101, 2 ^ 27, 1, 0, 3 ^ 7, 2⟩

private theorem clock32EarlySecond101Checked :
    (⟨0, 0, [
    ⟨9696, 6, 0, 1, false, 0, 5, false⟩,
    ⟨1241010, 13, 0, 2, false, 0, 7, false⟩,
    ⟨620460, 12, 0, 4, true, 11, 10, true⟩,
    ⟨310338, 11, 0, 3, false, 6, 5, false⟩,
    ⟨3637, 3, 1, 0, false, 8, 0, true⟩,
    ⟨77574, 9, 0, 1, false, 2, 8, false⟩,
    ⟨9928764, 16, 0, 3, false, 8, 15, false⟩],
      (15, 0)⟩ : TriplingAffineCofactorChart).checked clock32EarlySecond101Family = true := by decide

private theorem clock32EarlySecond101Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 101) (hprice : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 7 * v) := by
  simpa only [clock32EarlySecond101Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlySecond101Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock32EarlySecond911Family : TriplingAffineCofactorFamily :=
  ⟨1458, 911, 2 ^ 25, 1, 0, 3 ^ 7, 2⟩

private theorem clock32EarlySecond911Checked :
    (⟨0, 0, [
    ⟨119406592, 18, 0, 0, false, 0, 17, false⟩,
    ⟨489089400696, 30, 0, 3, true, 3, 15, false⟩,
    ⟨3821010984, 23, 0, 2, true, 29, 22, false⟩,
    ⟨14925826, 15, 0, 0, true, 16, 8, false⟩],
      (14, 0)⟩ : TriplingAffineCofactorChart).checked clock32EarlySecond911Family = true := by decide

private theorem clock32EarlySecond911Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 911) (hprice : 2 ^ 25 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 7 * v) := by
  simpa only [clock32EarlySecond911Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlySecond911Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock32EarlySecond425Family : TriplingAffineCofactorFamily :=
  ⟨1458, 425, 2 ^ 13, 1, 0, 3 ^ 7, 2⟩

private theorem clock32EarlySecond425Checked :
    (⟨0, 0, [
    ⟨870400, 12, 0, 0, false, 0, 11, false⟩,
    ⟨55705590, 18, 0, 3, true, 0, 6, false⟩,
    ⟨870402, 12, 0, 1, true, 9, 3, false⟩,
    ⟨13926420, 16, 0, 2, false, 0, 4, false⟩],
      (15, 0)⟩ : TriplingAffineCofactorChart).checked clock32EarlySecond425Family = true := by decide

private theorem clock32EarlySecond425Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 425) (hprice : 2 ^ 13 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 7 * v) := by
  simpa only [clock32EarlySecond425Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlySecond425Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock32EarlyThirdLowerEnd875Family : TriplingAffineCofactorFamily :=
  ⟨1458, 875, 2 ^ 16, 3 ^ 5, 2, 3 ^ 7, 2⟩

private theorem clock32EarlyThirdLowerEnd875Checked :
    (⟨0, 0, [
    ⟨917504604, 21, 0, 3, false, 0, 20, false⟩,
    ⟨114688071, 18, 0, 2, true, 11, 8, false⟩],
      (17, 0)⟩ : TriplingAffineCofactorChart).checked clock32EarlyThirdLowerEnd875Family = true := by decide

private theorem clock32EarlyThirdLowerEnd875Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 875) (hprice : 2 ^ 16 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 5 * v) ↔ P (2 + 3 ^ 7 * v) := by
  simpa only [clock32EarlyThirdLowerEnd875Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlyThirdLowerEnd875Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock32EarlyThirdLowerEnd389Family : TriplingAffineCofactorFamily :=
  ⟨1458, 389, 2 ^ 14, 3 ^ 5, 2, 3 ^ 7, 2⟩

private theorem clock32EarlyThirdLowerEnd389Checked :
    (⟨0, 0, [
    ⟨1593354, 13, 0, 1, false, 0, 12, false⟩,
    ⟨3186694, 14, 0, 0, false, 12, 13, false⟩,
    ⟨50987079, 18, 0, 2, true, 8, 12, false⟩],
      (17, 0)⟩ : TriplingAffineCofactorChart).checked clock32EarlyThirdLowerEnd389Family = true := by decide

private theorem clock32EarlyThirdLowerEnd389Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 389) (hprice : 2 ^ 14 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 5 * v) ↔ P (2 + 3 ^ 7 * v) := by
  simpa only [clock32EarlyThirdLowerEnd389Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlyThirdLowerEnd389Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock32EarlyThirdLowerEnd1361Family : TriplingAffineCofactorFamily :=
  ⟨1458, 1361, 2 ^ 15, 3 ^ 5, 2, 3 ^ 7, 2⟩

private theorem clock32EarlyThirdLowerEnd1361Checked :
    (⟨0, 0, [
    ⟨178389000, 18, 0, 3, false, 0, 17, false⟩,
    ⟨22298626, 15, 0, 0, true, 11, 8, false⟩],
      (14, 0)⟩ : TriplingAffineCofactorChart).checked clock32EarlyThirdLowerEnd1361Family = true := by decide

private theorem clock32EarlyThirdLowerEnd1361Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 1458 = 1361) (hprice : 2 ^ 15 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 5 * v) ↔ P (2 + 3 ^ 7 * v) := by
  simpa only [clock32EarlyThirdLowerEnd1361Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlyThirdLowerEnd1361Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock32EarlyThirdUpper173Family : TriplingAffineCofactorFamily :=
  ⟨972, 173, 2 ^ 28, 1, 0, 3 ^ 5, 2⟩

private theorem clock32EarlyThirdUpper173Checked :
    (⟨0, 0, [
    ⟨2176843356, 24, 0, 3, false, 0, 22, false⟩,
    ⟨544210578, 22, 0, 2, false, 15, 13, false⟩,
    ⟨1062909, 13, 0, 3, true, 22, 13, true⟩],
      (11, 0)⟩ : TriplingAffineCofactorChart).checked clock32EarlyThirdUpper173Family = true := by decide

private theorem clock32EarlyThirdUpper173Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 173) (hprice : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 5 * v) := by
  simpa only [clock32EarlyThirdUpper173Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlyThirdUpper173Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock32EarlyThirdUpper659Family : TriplingAffineCofactorFamily :=
  ⟨972, 659, 2 ^ 27, 1, 0, 3 ^ 5, 2⟩

private theorem clock32EarlyThirdUpper659Checked :
    (⟨0, 0, [
    ⟨253053, 9, 0, 2, false, 0, 7, true⟩,
    ⟨506097, 10, 0, 2, false, 2, 3, true⟩,
    ⟨253044, 9, 0, 4, true, 10, 9, true⟩,
    ⟨15822, 5, 0, 3, false, 4, 0, false⟩,
    ⟨63270, 7, 0, 2, false, 0, 2, true⟩,
    ⟨2024460, 12, 0, 3, false, 3, 8, true⟩],
      (10, 0)⟩ : TriplingAffineCofactorChart).checked clock32EarlyThirdUpper659Family = true := by decide

private theorem clock32EarlyThirdUpper659Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 972 = 659) (hprice : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 5 * v) := by
  simpa only [clock32EarlyThirdUpper659Family, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlyThirdUpper659Checked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock32EarlyFourthFamily : TriplingAffineCofactorFamily :=
  ⟨162, 119, 2 ^ 25, 1, 0, 3 ^ 5, 2⟩

private theorem clock32EarlyFourthChecked :
    (⟨0, 0, [
    ⟨274185, 9, 0, 4, true, 0, 8, true⟩,
    ⟨68553, 7, 0, 3, false, 2, 0, true⟩,
    ⟨274194, 9, 0, 2, false, 0, 2, false⟩],
      (8, 0)⟩ : TriplingAffineCofactorChart).checked clock32EarlyFourthFamily = true := by decide

private theorem clock32EarlyFourthComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 119) (hprice : 2 ^ 25 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 5 * v) := by
  simpa only [clock32EarlyFourthFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlyFourthChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock32EarlySeventhFamily : TriplingAffineCofactorFamily :=
  ⟨4374, 1415, 2 ^ 16, 1, 0, 3 ^ 7, 2⟩

private theorem clock32EarlySeventhChecked :
    (⟨0, 0, [
    ⟨45280, 6, 1, 0, false, 0, 5, false⟩,
    ⟨1931940, 13, 0, 2, true, 0, 7, false⟩,
    ⟨494579628, 21, 0, 3, false, 3, 11, false⟩,
    ⟨4346884, 11, 2, 0, false, 19, 9, false⟩,
    ⟨61822306, 18, 0, 0, false, 9, 16, false⟩],
      (17, 0)⟩ : TriplingAffineCofactorChart).checked clock32EarlySeventhFamily = true := by decide

private theorem clock32EarlySeventhComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 4374 = 1415) (hprice : 2 ^ 16 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (2 + 3 ^ 7 * v) := by
  simpa only [clock32EarlySeventhFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlySeventhChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock32EarlyFourthEndFamily : TriplingAffineCofactorFamily :=
  ⟨162, 119, 2 ^ 14, 3 ^ 5, 2, 3 ^ 6, 0⟩

private theorem clock32EarlyFourthEndChecked :
    (⟨0, 0, [
    ⟨4386906, 13, 0, 3, false, 0, 12, false⟩,
    ⟨8773686, 14, 0, 2, false, 12, 13, false⟩,
    ⟨4386828, 13, 0, 1, false, 8, 7, false⟩],
      (13, 1)⟩ : TriplingAffineCofactorChart).checked clock32EarlyFourthEndFamily = true := by decide

private theorem clock32EarlyFourthEndComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 119) (hprice : 2 ^ 14 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 5 * v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock32EarlyFourthEndFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlyFourthEndChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock32EarlyThirdUpperEndFamily : TriplingAffineCofactorFamily :=
  ⟨486, 173, 2 ^ 13, 3 ^ 5, 2, 3 ^ 6, 0⟩

private theorem clock32EarlyThirdUpperEndChecked :
    (⟨0, 0, [
    ⟨2125854, 13, 0, 2, false, 0, 12, false⟩,
    ⟨8503308, 15, 0, 2, false, 12, 14, false⟩],
      (15, 1)⟩ : TriplingAffineCofactorChart).checked clock32EarlyThirdUpperEndFamily = true := by decide

private theorem clock32EarlyThirdUpperEndComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 173) (hprice : 2 ^ 13 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 5 * v) ↔ P (3 ^ 6 * v) := by
  simpa only [clock32EarlyThirdUpperEndFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlyThirdUpperEndChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock32EarlyShortFromSixFamily : TriplingAffineCofactorFamily :=
  ⟨18, 11, 2 ^ 17, 3 ^ 6, 0, 3 ^ 8, 2⟩

private theorem clock32EarlyShortFromSixChecked :
    (⟨0, 0, [
    ⟨7299243, 14, 0, 2, true, 1, 14, false⟩],
      (13, 0)⟩ : TriplingAffineCofactorChart).checked clock32EarlyShortFromSixFamily = true := by decide

private theorem clock32EarlyShortFromSixComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 18 = 11) (hprice : 2 ^ 17 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ 6 * v) ↔ P (2 + 3 ^ 8 * v) := by
  simpa only [clock32EarlyShortFromSixFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlyShortFromSixChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock32EarlyThirdLowerNineFamily : TriplingAffineCofactorFamily :=
  ⟨54, 11, 2 ^ 27, 1, 0, 9, 0⟩

private theorem clock32EarlyThirdLowerNineChecked :
    (⟨0, 0, [
    ⟨4887, 5, 0, 3, false, 1, 5, true⟩,
    ⟨9747, 6, 0, 3, false, 2, 3, true⟩,
    ⟨19467, 7, 0, 3, false, 4, 5, true⟩,
    ⟨9729, 6, 0, 2, false, 3, 2, true⟩,
    ⟨9558, 6, 0, 4, false, 6, 6, true⟩,
    ⟨19035, 7, 0, 4, false, 4, 5, true⟩,
    ⟨1191, 3, 0, 1, true, 6, 2, true⟩],
      (3, 1)⟩ : TriplingAffineCofactorChart).checked clock32EarlyThirdLowerNineFamily = true := by decide

private theorem clock32EarlyThirdLowerNineComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 54 = 11) (hprice : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (v) ↔ P (9 * v) := by
  simpa only [clock32EarlyThirdLowerNineFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlyThirdLowerNineChecked hr
      (Nat.mod_one _).symm hprice hbelow

private def clock32EarlyDyadicToMixedTwoFamily : TriplingAffineCofactorFamily :=
  ⟨486, 443, 2 ^ 5, 3 ^ 3, 2, 3 ^ 4, 2⟩

private theorem clock32EarlyDyadicToMixedTwoChecked :
    (⟨0, 0, [
    ⟨85059, 7, 0, 2, false, 0, 6, false⟩],
      (6, 0)⟩ : TriplingAffineCofactorChart).checked clock32EarlyDyadicToMixedTwoFamily = true := by decide

private theorem clock32EarlyDyadicToMixedTwoComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 443) (hprice : 2 ^ 5 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 3 ^ 3 * v) ↔ P (2 + 3 ^ 4 * v) := by
  simpa only [clock32EarlyDyadicToMixedTwoFamily, one_mul, add_zero, Nat.add_comm] using
    triplingAgreement_of_affineCofactorChart hp hW clock32EarlyDyadicToMixedTwoChecked hr
      (Nat.mod_one _).symm hprice hbelow

private theorem clock32EarlyLowResidue {d D u v r : ℕ}
    (hshape : 3 ^ D * u = 1 + 2 ^ 32 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hr : r < 2 * 3 ^ (D + 2)) (hrodd : Odd r)
    (hcop : Nat.Coprime (3 ^ (D + 2)) (2 ^ (d + 32))) (hcop₂ : Nat.Coprime 2 (3 ^ (D + 2)))
    (htest : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 32) * r) (3 ^ D)) :
    v % (2 * 3 ^ (D + 2)) = r := by
  let k := (2 ^ d * u) / 9
  have hu : 2 ^ d * u = 1 + 9 * k := by
    dsimp [k]
    rw [← hadm]
    exact (Nat.mod_add_div _ _).symm
  have hprod : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 32) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  have hm : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 32) * v) (3 ^ D) := by
    change (2 ^ d + 2 ^ (d + 32) * v) % (3 ^ (D + 2)) = 3 ^ D % (3 ^ (D + 2))
    rw [← hprod, hu, show 3 ^ D * (1 + 9 * k) = 3 ^ D + 3 ^ (D + 2) * k by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left]
  have hternary := (Nat.ModEq.add_left_cancel' (2 ^ d) (hm.trans htest.symm)).cancel_left_of_coprime hcop
  have hparity : Nat.ModEq 2 v r := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hrodd).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop₂).mp ⟨hparity, hternary⟩
  change v % (2 * 3 ^ (D + 2)) = r % (2 * 3 ^ (D + 2)) at hboth
  rwa [Nat.mod_eq_of_lt hr] at hboth

private theorem clock32EarlySecondSplit {v : ℕ} (hr : v % 162 = 101) :
    v % 486 = 101 ∨ v % 486 = 263 ∨ v % 486 = 425 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 162 ∣ 486)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 486)
  omega

private theorem clock32EarlySecond425Split {v : ℕ} (hr : v % 486 = 425) :
    v % 1458 = 425 ∨ v % 1458 = 911 ∨ v % 1458 = 1397 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 1458)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 1458)
  omega

private theorem clock32EarlyThirdLowerSplit {v : ℕ} (hr : v % 486 = 389) :
    v % 1458 = 389 ∨ v % 1458 = 875 ∨ v % 1458 = 1361 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 1458)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 1458)
  omega

private theorem clock32EarlyThirdUpperSplit {v : ℕ} (hr : v % 486 = 173) :
    v % 972 = 173 ∨ v % 972 = 659 := by
  have hmod := Nat.mod_mod_of_dvd v (by decide : 486 ∣ 972)
  rw [hr] at hmod
  have hlt := Nat.mod_lt v (by decide : 0 < 972)
  omega

def triplingClockThirtyTwoEarlyShallowExponent (D : ℕ) : ℕ :=
  if D = 2 then 15 else if D = 3 then 14 else if D ≤ 5 then 12 else
    if D = 6 then 11 else if D ≤ 8 then 9 else if D = 9 then 8 else 7

def triplingClockThirtyTwoEarlyShallowPrice (d D : ℕ) : ℕ :=
  if D = 2 then 2 ^ 28 else if D = 3 then (if d = 0 then 2 ^ 27 else 2 ^ 28) else
    if D = 4 then 2 ^ 25 else if D = 5 then 2 ^ 23 else if D = 6 then 2 ^ 21 else 2 ^ 18

private theorem clock32EarlyBudgetCheck : ∀ D : Fin 11, ∀ d : Fin 9, 2 ≤ D.val →
    (D.val = d.val + 2 ∨ D.val = d.val + 3) →
    3 ^ D.val * triplingClockThirtyTwoEarlyShallowPrice d.val D.val ≤ 2 ^ (d.val + 32) := by decide

theorem triplingClockThirtyTwoEarlyShallowBudget {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 32 * v) :
    triplingClockThirtyTwoEarlyShallowPrice d D * v ≤ 2 ^ d * u := by
  have hcoef := clock32EarlyBudgetCheck ⟨D, by omega⟩ ⟨d, by omega⟩ hlo hphase
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 32) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock32EarlySecondPrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 101) (hprice : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 3 ^ 7 * v) := by
  rcases clock32EarlySecondSplit hr with hs | hs | hs
  · exact clock32EarlySecond101Comparison hp hW hs
      ((Nat.mul_le_mul_right v (by decide : 2 ^ 27 ≤ 2 ^ 28)).trans hprice) hbelow
  · exact clock32EarlySecond263Comparison hp hW hs hprice hbelow
  · rcases clock32EarlySecond425Split hs with ht | ht | ht
    · exact clock32EarlySecond425Comparison hp hW ht
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 13 ≤ 2 ^ 28)).trans hprice) hbelow
    · exact clock32EarlySecond911Comparison hp hW ht
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 25 ≤ 2 ^ 28)).trans hprice) hbelow
    · exact clock32EarlySecond1397Comparison hp hW ht hprice hbelow

private theorem clock32EarlyThirdLowPrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 486 = 389) (hprice : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 3 ^ 7 * v) := by
  have hr54 : v % 54 = 11 := by rw [← Nat.mod_mod_of_dvd v (by decide : 54 ∣ 486), hr]
  have hsize : triplingPositiveSmallPhaseBase v 4 ≤ triplingPositiveSmallPhaseBase 1 4 * v := by
    unfold triplingPositiveSmallPhaseBase
    rw [mul_one, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add hv.pos le_rfl
  have hcap : 1048576 * triplingPositiveSmallPhaseBase v 4 < W b := by
    refine (Nat.mul_le_mul_left _ hsize).trans_lt ?_
    rw [← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right
      (by decide : 1048576 * triplingPositiveSmallPhaseBase 1 4 < 2 ^ 27) hv.pos).trans_le
      (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have h2 : P (9 * v) ↔ P (2 + 3 ^ 4 * v) :=
    triplingPositive_smallPhaseCapWindow hp hW.2.1 (a := 4) (z := 5) hv (by decide) (by decide) hcap hbelow
  have h3 := clock32EarlyMixedTwoOnResidue hp hW (i := 2) (n := 81) (by decide) hv hr
    (by decide) (by decide) (by decide) (by decide)
    ((Nat.mul_le_mul_right v (by decide : 3 + 2 ^ (2 * 2 + 4) ≤ 2 ^ 27)).trans hprice) hbelow
  have hfinish : P (2 + 3 ^ 5 * v) ↔ P (2 + 3 ^ 7 * v) := by
    rcases clock32EarlyThirdLowerSplit hr with hs | hs | hs
    · exact clock32EarlyThirdLowerEnd389Comparison hp hW hs
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 14 ≤ 2 ^ 27)).trans hprice) hbelow
    · exact clock32EarlyThirdLowerEnd875Comparison hp hW hs
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 16 ≤ 2 ^ 27)).trans hprice) hbelow
    · exact clock32EarlyThirdLowerEnd1361Comparison hp hW hs
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 15 ≤ 2 ^ 27)).trans hprice) hbelow
  exact (clock32EarlyThirdLowerNineComparison hp hW hr54 hprice hbelow).trans
    (h2.trans (h3.trans hfinish))

private theorem clock32EarlyThirdHighPrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 486 = 173) (hprice : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ 6 * v) := by
  have h3 : P v ↔ P (2 + 3 ^ 5 * v) := by
    rcases clock32EarlyThirdUpperSplit hr with hs | hs
    · exact clock32EarlyThirdUpper173Comparison hp hW hs hprice hbelow
    · exact clock32EarlyThirdUpper659Comparison hp hW hs
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 27 ≤ 2 ^ 28)).trans hprice) hbelow
  exact h3.trans (clock32EarlyThirdUpperEndComparison hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 13 ≤ 2 ^ 28)).trans hprice) hbelow)

private theorem clock32EarlyDyadicGuard {d D u v : ℕ} (hD : D = 5 ∨ D = 6)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 32 * v)
    (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1) :
    ((4096 * v - 20) / 27) % 243 ≠ 1 ∧ ((4096 * v - 20) / 27) % 243 ≠ 226 := by
  rcases hD with rfl | rfl
  · rcases (show d = 2 ∨ d = 3 by omega) with rfl | rfl
    · have hr : v % 4374 = 2387 := clock32EarlyLowResidue (r := 2387) hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      exact clock32EarlyDyadicExclusions (q := 362116) (s := 663552) (n := 81) hr
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hr : v % 4374 = 1901 := clock32EarlyLowResidue (r := 1901) hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      exact clock32EarlyDyadicExclusions (q := 288388) (s := 663552) (n := 81) hr
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rcases (show d = 3 ∨ d = 4 by omega) with rfl | rfl
    · have hr : v % 13122 = 2873 := clock32EarlyLowResidue (r := 2873) hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      exact clock32EarlyDyadicExclusions (q := 435844) (s := 1990656) (n := 243) hr
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hr : v % 13122 = 8705 := clock32EarlyLowResidue (r := 8705) hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      exact clock32EarlyDyadicExclusions (q := 1320580) (s := 1990656) (n := 243) hr
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem clock32EarlyDyadicMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 486 = 443)
    (hdguard : ((4096 * v - 20) / 27) % 243 ≠ 1 ∧ ((4096 * v - 20) / 27) % 243 ≠ 226)
    (hprice : 2 ^ 17 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ 6 * v) := by
  have h1 := clock32EarlyDyadicEntry hp hW hv hr hdguard
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 8 ≤ 2 ^ 17)).trans hprice) hbelow
  have h2 := clock32EarlyDyadicToMixedTwoComparison hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 5 ≤ 2 ^ 17)).trans hprice) hbelow
  have h3 := clock32EarlyMixedTwoOnResidue hp hW (i := 2) (n := 81) (by decide) hv hr
    (by decide) (by decide) (by decide) (by decide)
    ((Nat.mul_le_mul_right v (by decide : 3 + 2 ^ (2 * 2 + 4) ≤ 2 ^ 17)).trans hprice) hbelow
  have hr162 : v % 162 = 119 := by rw [← Nat.mod_mod_of_dvd v (by decide : 162 ∣ 486), hr]
  have h6 := clock32EarlyFourthEndComparison hp hW hr162
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 14 ≤ 2 ^ 17)).trans hprice) hbelow
  exact h1.trans (h2.trans (h3.trans h6))

theorem triplingClockThirtyTwoEarlyShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 32 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : triplingClockThirtyTwoEarlyShallowPrice d D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + 3 ^ triplingClockThirtyTwoEarlyShallowExponent D * v) := by
  have h18 : v % 18 = 11 :=
    triplingUpperCofactorResidue (m := 2) (r := 11) hlo (by decide) hshape hv (by decide)
  have h9 : v % 9 = 2 := by rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 18), h18]
  have hguard : 7 ≤ 6 ∨ (v % 9 ≠ 4 ∧ v % 9 ≠ 8) := by rw [h9]; decide
  have finish (z B : ℕ) (hz : 6 ≤ z) (hcoef : triplingPositiveNineteenMixedWindowPrice z ≤ B)
      (hbudget : B * v ≤ b) (hin : P v ↔ P (2 + 3 ^ 8 * v)) : P v ↔ P (2 + 3 ^ (z + 2) * v) :=
    hin.trans (triplingPositive_mixedWindowFromNineteen hp hW hv (by decide) hz hguard
      ((Nat.mul_le_mul_right v hcoef).trans hbudget) hbelow)
  have fromPureSix (B : ℕ) (hcoef : 2 ^ 17 ≤ B) (hbudget : B * v ≤ b)
      (hin : P v ↔ P (3 ^ 6 * v)) : P v ↔ P (2 + 3 ^ 8 * v) :=
    hin.trans (clock32EarlyShortFromSixComparison hp hW h18
      ((Nat.mul_le_mul_right v hcoef).trans hbudget) hbelow)
  by_cases h2 : D = 2
  · subst D
    have hd : d = 0 := by omega
    subst d
    have hr : v % 162 = 101 := clock32EarlyLowResidue (r := 101) hshape hadm hv
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hraw : 2 ^ 28 * v ≤ b := hprice
    have h5 := clock32EarlySecondPrefix hp hW hr hraw hbelow
    have h6 := h5.trans (clock32EarlyMixedTwoOnResidue hp hW (i := 5) (n := 81) (by decide) hv hr
      (by decide) (by decide) (by decide) (by decide)
      ((Nat.mul_le_mul_right v (by decide : 3 + 2 ^ (2 * 5 + 4) ≤ 2 ^ 28)).trans hraw) hbelow)
    exact finish 13 (2 ^ 28) (by decide) (by decide) hraw h6
  by_cases h3 : D = 3
  · subst D
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · have hr : v % 486 = 389 := clock32EarlyLowResidue (r := 389) hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      have hraw : 2 ^ 27 * v ≤ b := hprice
      have h5 := clock32EarlyThirdLowPrefix hp hW hv hr hraw hbelow
      have h6 := h5.trans (clock32EarlyMixedTwoOnResidue hp hW (i := 5) (n := 81) (by decide) hv hr
        (by decide) (by decide) (by decide) (by decide)
        ((Nat.mul_le_mul_right v (by decide : 3 + 2 ^ (2 * 5 + 4) ≤ 2 ^ 27)).trans hraw) hbelow)
      exact finish 12 (2 ^ 27) (by decide) (by decide) hraw h6
    · have hr : v % 486 = 173 := clock32EarlyLowResidue (r := 173) hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      have hraw : 2 ^ 28 * v ≤ b := hprice
      have hpure := clock32EarlyThirdHighPrefix hp hW hr hraw hbelow
      exact finish 12 (2 ^ 28) (by decide) (by decide) hraw (fromPureSix (2 ^ 28) (by decide) hraw hpure)
  by_cases h4 : D = 4
  · subst D
    have hr : v % 162 = 119 :=
      triplingUpperCofactorResidue (m := 4) (r := 119) (by decide) (by decide) hshape hv (by decide)
    have hraw : 2 ^ 25 * v ≤ b := hprice
    have hpure := (clock32EarlyFourthComparison hp hW hr hraw hbelow).trans
      (clock32EarlyFourthEndComparison hp hW hr
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 14 ≤ 2 ^ 25)).trans hraw) hbelow)
    exact finish 10 (2 ^ 25) (by decide) (by decide) hraw (fromPureSix (2 ^ 25) (by decide) hraw hpure)
  by_cases h6 : D ≤ 6
  · have hD : D = 5 ∨ D = 6 := by omega
    have hr : v % 486 = 443 :=
      triplingUpperCofactorResidue (m := 5) (r := 443) (by omega) (by decide) hshape hv (by decide)
    have hd := clock32EarlyDyadicGuard hD hphase hshape hv hadm
    rcases hD with rfl | rfl
    · have hraw : 2 ^ 23 * v ≤ b := hprice
      have hpure := clock32EarlyDyadicMiddle hp hW hv hr hd
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 17 ≤ 2 ^ 23)).trans hraw) hbelow
      exact finish 10 (2 ^ 23) (by decide) (by decide) hraw (fromPureSix (2 ^ 23) (by decide) hraw hpure)
    · have hraw : 2 ^ 21 * v ≤ b := hprice
      have hpure := clock32EarlyDyadicMiddle hp hW hv hr hd
        ((Nat.mul_le_mul_right v (by decide : 2 ^ 17 ≤ 2 ^ 21)).trans hraw) hbelow
      exact finish 9 (2 ^ 21) (by decide) (by decide) hraw (fromPureSix (2 ^ 21) (by decide) hraw hpure)
  have hr : v % 4374 = 1415 :=
    triplingUpperCofactorResidue (m := 7) (r := 1415) (by omega) (by decide) hshape hv (by decide)
  have hraw : 2 ^ 18 * v ≤ b := by
    simpa only [triplingClockThirtyTwoEarlyShallowPrice, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right h4, ite_eq_right (show D ≠ 5 by omega), ite_eq_right (show D ≠ 6 by omega)] using hprice
  have h5 := clock32EarlySeventhComparison hp hW hr
    ((Nat.mul_le_mul_right v (by decide : 2 ^ 16 ≤ 2 ^ 18)).trans hraw) hbelow
  have h6' := h5.trans (clock32EarlyMixedTwoOnResidue hp hW (i := 5) (n := 81) (by decide) hv hr
    (by decide) (by decide) (by decide) (by decide)
    ((Nat.mul_le_mul_right v (by decide : 3 + 2 ^ (2 * 5 + 4) ≤ 2 ^ 18)).trans hraw) hbelow)
  rcases (show D = 7 ∨ D = 8 ∨ D = 9 ∨ D = 10 by omega) with rfl | rfl | rfl | rfl
  · exact finish 7 (2 ^ 18) (by decide) (by decide) hraw h6'
  · exact finish 7 (2 ^ 18) (by decide) (by decide) hraw h6'
  · exact h6'
  · exact h5

private theorem clock32EarlyReference : ∀ D : Fin 11, 2 ≤ D.val →
    TriplingScaledClockReplay D.val 32 0 (triplingClockThirtyTwoEarlyShallowExponent D.val) 2 1 := by decide

theorem triplingClockThirtyTwoEarlyShallowLanding {D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hshape : 3 ^ D * u = 1 + 2 ^ 32 * v) :
    shortcutStep^[32] u = 2 + 3 ^ triplingClockThirtyTwoEarlyShallowExponent D * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (32 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hland, hodds⟩ := clock32EarlyReference ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (Nat.zero_le D) hx hland hodds

theorem triplingAgreement_of_clockThirtyTwoEarlyShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 32 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hshape
    omega
  have hleft := (clock32EarlyLabel hp (shortcutFork_halvings d u)).trans
    (clock32EarlyLabel hp (triplingClockThirtyTwoEarlyShallowLanding hlo hhi hshape))
  have hcmp := triplingClockThirtyTwoEarlyShallowComparison hp hW hlo hhi hphase hshape hv hadm
    (triplingClockThirtyTwoEarlyShallowBudget hlo hhi hphase hshape) hbelow
  exact hleft.trans (hcmp.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 32) hphase hshape).symm)

#print axioms triplingPositive_nextMixedFromTwo
#print axioms triplingClockThirtyTwoEarlyShallowBudget
#print axioms triplingClockThirtyTwoEarlyShallowComparison
#print axioms triplingClockThirtyTwoEarlyShallowLanding
#print axioms triplingAgreement_of_clockThirtyTwoEarlyShallow

end CollatzConjecture
