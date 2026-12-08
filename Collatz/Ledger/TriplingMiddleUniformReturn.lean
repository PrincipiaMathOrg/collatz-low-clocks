import Collatz.Ledger.TriplingEarlySignedCutoff
import Collatz.Ledger.TriplingUpperEvenHelper

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private structure MiddleUniformChart where
  clock : ℕ
  denominator : ℕ
  exponent : ℕ
  offset : ℕ
  precision : ℕ
  priceExponent : ℕ
  residue : ℕ
  leftSeed : ℕ
  leftStride : ℕ
  path : List EarlySignedStep
  finish : ℕ × ℕ

private def MiddleUniformChart.period (c : MiddleUniformChart) : ℕ := 2 * 3 ^ c.precision

private def MiddleUniformChart.left (c : MiddleUniformChart) : EarlySignedAffine :=
  ⟨c.leftSeed, c.leftStride⟩

private def MiddleUniformChart.right (c : MiddleUniformChart) : EarlySignedAffine :=
  ⟨c.residue, c.period⟩

private def MiddleUniformChart.budget (c : MiddleUniformChart) : EarlySignedAffine :=
  ⟨2 ^ c.priceExponent * c.residue, 2 ^ c.priceExponent * c.period⟩

private def MiddleUniformChart.Checked (c : MiddleUniformChart) : Prop :=
  c.residue < c.period ∧ Odd c.residue ∧
    (1 + 2 ^ c.clock * c.residue) % 3 ^ c.precision = 0 ∧
    3 ^ c.denominator * c.leftSeed = c.offset + 3 ^ c.exponent * c.residue ∧
    3 ^ c.denominator * c.leftStride = 3 ^ c.exponent * c.period ∧
    earlySignedCheck c.budget c.right 0 c.finish c.left c.path = true

private structure MiddleUniformRow (c : MiddleUniformChart) (D : ℕ) where
  uSeed : ℕ
  vSeed : ℕ
  shape : 3 ^ D * uSeed = 1 + 2 ^ c.clock * vSeed
  small : vSeed < 3 ^ D
  landing : 3 ^ c.denominator * shortcutStep^[c.clock] uSeed =
    c.offset + 3 ^ c.exponent * vSeed
  slope : 3 ^ c.denominator * shortcutSlope c.clock uSeed = 3 ^ c.exponent * 3 ^ D

private theorem middleUniformLanding {c : MiddleUniformChart} {D u v : ℕ}
    (row : MiddleUniformRow c D) (hshape : 3 ^ D * u = 1 + 2 ^ c.clock * v) :
    3 ^ c.denominator * shortcutStep^[c.clock] u = c.offset + 3 ^ c.exponent * v := by
  have hmod : Nat.ModEq (3 ^ D) (1 + 2 ^ c.clock * v) (1 + 2 ^ c.clock * row.vSeed) := by
    rw [← hshape, ← row.shape]
    change (3 ^ D * u) % 3 ^ D = (3 ^ D * row.uSeed) % 3 ^ D
    simp
  have hvmod := (Nat.ModEq.add_left_cancel' 1 hmod).cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left D).pow_right c.clock)
  change v % 3 ^ D = row.vSeed % 3 ^ D at hvmod
  rw [Nat.mod_eq_of_lt row.small] at hvmod
  let j := v / 3 ^ D
  have hv : v = row.vSeed + 3 ^ D * j := by rw [← hvmod]; exact (Nat.mod_add_div _ _).symm
  have hu : u = row.uSeed + 2 ^ c.clock * j := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ D)
    rw [mul_add, row.shape, hshape, hv]
    ring
  rw [hu, shortcutIterate_add_pow, mul_add, ← mul_assoc, row.landing, row.slope, hv]
  ring

private theorem middleUniformOddResidue {D u v g r m : ℕ} (hD : m ≤ D)
    (hv : Odd v) (hr : Odd r) (hsmall : r < 2 * 3 ^ m)
    (hseed : (1 + 2 ^ g * r) % 3 ^ m = 0)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) :
    v % (2 * 3 ^ m) = r := by
  have hdiv : 3 ^ m ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hmod : Nat.ModEq (3 ^ m) (1 + 2 ^ g * v) (1 + 2 ^ g * r) := by
    change (1 + 2 ^ g * v) % 3 ^ m = (1 + 2 ^ g * r) % 3 ^ m
    rw [← hshape, Nat.mod_eq_zero_of_dvd hdiv, hseed]
  have hpow := (Nat.ModEq.add_left_cancel' 1 hmod).cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left m).pow_right g)
  have hparity : Nat.ModEq 2 v r := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hr).symm
  have h := (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 3).pow_right m)).mp
    ⟨hparity, hpow⟩
  change v % (2 * 3 ^ m) = r % (2 * 3 ^ m) at h
  rwa [Nat.mod_eq_of_lt hsmall] at h

private theorem middleUniformPrice {d D u g v p : ℕ}
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hcoeff : 2 ^ p * 3 ^ D ≤ 2 ^ (d + g)) :
    2 ^ p * v ≤ 2 ^ d * u := by
  have hb : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + g) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  calc
    3 ^ D * (2 ^ p * v) = (2 ^ p * 3 ^ D) * v := by ring
    _ ≤ 2 ^ (d + g) * v := Nat.mul_le_mul_right v hcoeff
    _ ≤ 3 ^ D * (2 ^ d * u) := by rw [hb]; exact Nat.le_add_left _ _

private theorem middleUniformCoefficient {lo hi d D g p : ℕ} (hlo : lo ≤ D)
    (hhi : D ≤ hi) (hphase : D = d + 2 ∨ D = d + 3)
    (hfixed : 2 ^ p * 3 ^ hi ≤ 2 ^ (lo - 3 + g)) :
    2 ^ p * 3 ^ D ≤ 2 ^ (d + g) := by
  have hd : lo - 3 ≤ d := by omega
  calc
    2 ^ p * 3 ^ D ≤ 2 ^ p * 3 ^ hi :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hhi)
    _ ≤ 2 ^ (lo - 3 + g) := hfixed
    _ ≤ 2 ^ (d + g) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hd g)

private theorem middleUniformLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A checked affine chart on the forced cofactor progression gives a return
for each exact prefix row having the indicated normalization. -/
private theorem middleUniformReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {c : MiddleUniformChart} {d D u v : ℕ} (hchart : c.Checked)
    (row : MiddleUniformRow c D) (hphase : D = d + 2 ∨ D = d + 3)
    (hg : 2 ≤ c.clock) (hm : c.precision ≤ D) (hv : Odd v)
    (hshape : 3 ^ D * u = 1 + 2 ^ c.clock * v)
    (hcoeff : 2 ^ c.priceExponent * 3 ^ D ≤ 2 ^ (d + c.clock))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hsmall, hodd, hseed, hleft, hstride, hchecked⟩ := hchart
  have hres : v % c.period = c.residue :=
    middleUniformOddResidue hm hv hodd hsmall hseed hshape
  let j := v / c.period
  have hvj : v = c.residue + c.period * j := by
    have h := (Nat.mod_add_div v c.period).symm
    rw [hres] at h
    exact h
  have hbudget : c.budget.value j ≤ 2 ^ d * u := by
    change 2 ^ c.priceExponent * c.residue + (2 ^ c.priceExponent * c.period) * j ≤ _
    rw [mul_assoc, ← mul_add, ← hvj]
    exact middleUniformPrice hshape hcoeff
  have hland : shortcutStep^[c.clock] u = c.left.value j := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ c.denominator)
    rw [middleUniformLanding row hshape]
    change c.offset + 3 ^ c.exponent * v = 3 ^ c.denominator * (c.leftSeed + c.leftStride * j)
    calc
      _ = (c.offset + 3 ^ c.exponent * c.residue) + (3 ^ c.exponent * c.period) * j := by
        rw [hvj]
        ring
      _ = _ := by rw [← hleft, ← hstride]; ring
  have hcore := earlySignedCheck_sound hp hW hchecked j hbudget hbelow
  change P (c.left.value j) ↔ P (c.residue + c.period * j) at hcore
  rw [← hvj] at hcore
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hx
    rw [hx, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ c.clock * v by positivity)) hshape
  have hupper := triplingUpperHalving_upperLabel hp hu hg hphase hshape
  exact (middleUniformLabel hp (shortcutFork_halvings d u)).trans
    ((middleUniformLabel hp hland).trans (hcore.trans hupper.symm))

private def middleClock71Group1 : MiddleUniformChart :=
  ⟨71, 0, 2, 2, 4, 30, 133, 1199, 1458, [
    ⟨2455299, 12, 0, 3, true, 0, 11, true⟩,
    ⟨1227663, 11, 0, 3, true, 3, 2, true⟩,
    ⟨2455353, 12, 0, 4, true, 3, 4, true⟩,
    ⟨1227717, 11, 0, 4, true, 3, 2, true⟩], (11, 1)⟩

private theorem middleClock71Group1_checked : middleClock71Group1.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock71Group1_row {D : ℕ} (hlo : 31 ≤ D) (hhi : D ≤ 32) :
    Nonempty (MiddleUniformRow middleClock71Group1 D) := by
  interval_cases D
  · exact ⟨⟨2103436269914719782019, 550248113702329, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1488206503783180796289, 1167921509986276, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock71Group1_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 31 ≤ D) (hhi : D ≤ 32) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 71 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock71Group1_row hlo hhi
  have hm : middleClock71Group1.precision ≤ D := by change 4 ≤ D; omega
  have hprice : 2 ^ middleClock71Group1.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock71Group1.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock71Group1_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock71Group2 : MiddleUniformChart :=
  ⟨71, 0, 1, 5, 6, 27, 1267, 3806, 4374, [
    ⟨1297701, 11, 0, 4, false, 1, 11, true⟩,
    ⟨2595321, 12, 0, 4, false, 2, 3, true⟩,
    ⟨1297647, 11, 0, 3, false, 4, 3, true⟩,
    ⟨2595267, 12, 0, 3, false, 2, 3, true⟩], (12, 1)⟩

private theorem middleClock71Group2_checked : middleClock71Group2.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock71Group2_row {D : ℕ} (hlo : 35 ≤ D) (hhi : D ≤ 40) :
    Nonempty (MiddleUniformRow middleClock71Group2 D) := by
  interval_cases D
  · exact ⟨⟨1366887226863167403667, 28963224342763891, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1242690156099330003505, 78994769441763598, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1201291132511384203451, 229089404738762719, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1974552538460343139049, 1129657216520757445, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨2232306340443329450915, 3831360651866741623, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨2318224274437658221537, 11936470957904694157, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock71Group2_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 35 ≤ D) (hhi : D ≤ 40) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 71 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock71Group2_row hlo hhi
  have hm : middleClock71Group2.precision ≤ D := by change 6 ≤ D; omega
  have hprice : 2 ^ middleClock71Group2.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock71Group2.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock71Group2_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock70Group1 : MiddleUniformChart :=
  ⟨70, 0, 2, 4, 6, 31, 347, 3127, 13122, [
    ⟨2845368, 14, 0, 4, false, 0, 13, true⟩,
    ⟨11381418, 16, 0, 3, false, 0, 2, true⟩], (16, 1)⟩

private theorem middleClock70Group1_checked : middleClock70Group1.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock70Group1_row {D : ℕ} (hlo : 31 ≤ D) (hhi : D ≤ 32) :
    Nonempty (MiddleUniformRow middleClock70Group1 D) := by
  interval_cases D
  · exact ⟨⟨922844649197308478595, 482822831120711, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨307614883065769492865, 482822831120711, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock70Group1_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 31 ≤ D) (hhi : D ≤ 32) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 70 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock70Group1_row hlo hhi
  have hm : middleClock70Group1.precision ≤ D := by change 6 ≤ D; omega
  have hprice : 2 ^ middleClock70Group1.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock70Group1.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock70Group1_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock70Group2 : MiddleUniformChart :=
  ⟨70, 0, 3, 2, 5, 31, 347, 9371, 13122, [
    ⟨133254, 8, 0, 2, false, 0, 7, true⟩,
    ⟨17055765, 15, 0, 4, false, 4, 11, true⟩,
    ⟨34111449, 16, 0, 4, false, 2, 3, true⟩], (15, 0)⟩

private theorem middleClock70Group2_checked : middleClock70Group2.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock70Group2_row {D : ℕ} (hlo : 33 ≤ D) (hhi : D ≤ 34) :
    Nonempty (MiddleUniformRow middleClock70Group2 D) := by
  interval_cases D
  · exact ⟨⟨496068834594393598763, 2335843019972552, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨558886818437268300729, 7894903586528075, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock70Group2_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 33 ≤ D) (hhi : D ≤ 34) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 70 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock70Group2_row hlo hhi
  have hm : middleClock70Group2.precision ≤ D := by change 5 ≤ D; omega
  have hprice : 2 ^ middleClock70Group2.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock70Group2.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock70Group2_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock70Group3 : MiddleUniformChart :=
  ⟨70, 0, 0, 3, 9, 27, 16385, 16388, 39366, [
    ⟨159080274, 19, 0, 4, false, 1, 19, true⟩,
    ⟨19885014, 16, 0, 4, true, 9, 6, true⟩], (15, 0)⟩

private theorem middleClock70Group3_checked : middleClock70Group3.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock70Group3_row {D : ℕ} (hlo : 35 ≤ D) (hhi : D ≤ 40) :
    Nonempty (MiddleUniformRow middleClock70Group3 D) := by
  interval_cases D
  · exact ⟨⟨186295606145756100243, 7894903586528075, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨62098535381918700081, 7894903586528075, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨20699511793972900027, 7894903586528075, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨793960917742931835625, 908462715368522801, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1051714719725918147491, 3610166150714506979, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1137632653720246918113, 11715276456752459513, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock70Group3_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 35 ≤ D) (hhi : D ≤ 40) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 70 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock70Group3_row hlo hhi
  have hm : middleClock70Group3.precision ≤ D := by change 9 ≤ D; omega
  have hprice : 2 ^ middleClock70Group3.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock70Group3.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock70Group3_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock69Group1 : MiddleUniformChart :=
  ⟨69, 0, 2, 8, 8, 28, 13087, 117791, 118098, [
    ⟨942328, 4, 4, 0, false, 0, 3, true⟩,
    ⟨2233666, 10, 1, 0, true, 0, 6, true⟩,
    ⟨186139, 8, 0, 0, true, 3, 1, true⟩,
    ⟨744555, 10, 0, 1, false, 0, 2, true⟩,
    ⟨11911941, 14, 0, 4, false, 6, 10, true⟩,
    ⟨23823801, 15, 0, 4, false, 2, 3, true⟩], (14, 0)⟩

private theorem middleClock69Group1_checked : middleClock69Group1.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock69Group1_row {D : ℕ} (hlo : 31 ≤ D) (hhi : D ≤ 32) :
    Nonempty (MiddleUniformRow middleClock69Group1 D) := by
  interval_cases D
  · exact ⟨⟨332548838838602826883, 347972265957475, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨307614883065769492865, 965645662241422, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock69Group1_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 31 ≤ D) (hhi : D ≤ 32) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 69 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock69Group1_row hlo hhi
  have hm : middleClock69Group1.precision ≤ D := by change 8 ≤ D; omega
  have hprice : 2 ^ middleClock69Group1.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock69Group1.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock69Group1_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock69Group2 : MiddleUniformChart :=
  ⟨69, 0, 2, 1, 5, 30, 451, 4060, 4374, [
    ⟨86598, 7, 0, 2, false, 1, 7, true⟩,
    ⟨11083797, 14, 0, 4, false, 4, 11, true⟩,
    ⟨22167513, 15, 0, 4, false, 2, 3, true⟩], (14, 0)⟩

private theorem middleClock69Group2_checked : middleClock69Group2.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock69Group2_row {D : ℕ} (hlo : 33 ≤ D) (hhi : D ≤ 34) :
    Nonempty (MiddleUniformRow middleClock69Group2 D) := by
  interval_cases D
  · exact ⟨⟨496068834594393598763, 4671686039945104, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨558886818437268300729, 15789807173056150, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock69Group2_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 33 ≤ D) (hhi : D ≤ 34) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 69 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock69Group2_row hlo hhi
  have hm : middleClock69Group2.precision ≤ D := by change 5 ≤ D; omega
  have hprice : 2 ^ middleClock69Group2.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock69Group2.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock69Group2_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock69Group3 : MiddleUniformChart :=
  ⟨69, 1, 0, 5, 7, 29, 4339, 1448, 1458, [
    ⟨740448, 10, 0, 3, false, 1, 10, true⟩,
    ⟨94776642, 17, 0, 4, false, 0, 7, true⟩,
    ⟨6508, 0, 2, 0, true, 17, 0, true⟩,
    ⟨1480932, 11, 0, 2, true, 0, 11, true⟩], (10, 0)⟩

private theorem middleClock69Group3_checked : middleClock69Group3.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock69Group3_row {D : ℕ} (hlo : 35 ≤ D) (hhi : D ≤ 40) :
    Nonempty (MiddleUniformRow middleClock69Group3 D) := by
  interval_cases D
  · exact ⟨⟨186295606145756100243, 15789807173056150, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨62098535381918700081, 15789807173056150, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨20699511793972900027, 15789807173056150, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨203665107384226183913, 466073713064053513, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨461418909367212495779, 3167777148410037691, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨547336843361541266401, 11272887454447990225, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock69Group3_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 35 ≤ D) (hhi : D ≤ 40) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 69 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock69Group3_row hlo hhi
  have hm : middleClock69Group3.precision ≤ D := by change 7 ≤ D; omega
  have hprice : 2 ^ middleClock69Group3.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock69Group3.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock69Group3_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock68Group1 : MiddleUniformChart :=
  ⟨68, 0, 3, 2, 4, 27, 11, 299, 4374, [
    ⟨3186, 6, 0, 3, true, 0, 5, true⟩,
    ⟨3243, 6, 0, 1, true, 6, 6, true⟩,
    ⟨6489, 7, 0, 2, true, 2, 3, true⟩,
    ⟨3249, 6, 0, 2, true, 5, 4, true⟩,
    ⟨1629, 5, 0, 2, true, 3, 2, true⟩], (5, 1)⟩

private theorem middleClock68Group1_checked : middleClock68Group1.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock68Group1_row {D : ℕ} (hlo : 26 ≤ D) (hhi : D ≤ 27) :
    Nonempty (MiddleUniformRow middleClock68Group1 D) := by
  interval_cases D
  · exact ⟨⟨233989723817165473881, 2015160781133, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨77996574605721824627, 2015160781133, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock68Group1_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 26 ≤ D) (hhi : D ≤ 27) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 68 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock68Group1_row hlo hhi
  have hm : middleClock68Group1.precision ≤ D := by change 4 ≤ D; omega
  have hprice : 2 ^ middleClock68Group1.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock68Group1.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock68Group1_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock68Group2 : MiddleUniformChart :=
  ⟨68, 0, 1, 5, 9, 27, 6491, 19478, 118098, [
    ⟨554041, 9, 2, 0, true, 1, 9, true⟩,
    ⟨277021, 8, 2, 0, true, 3, 2, true⟩,
    ⟨184681, 9, 1, 0, true, 3, 4, true⟩,
    ⟨92341, 8, 1, 0, true, 3, 2, true⟩,
    ⟨15754500, 17, 0, 4, false, 5, 14, true⟩], (16, 0)⟩

private theorem middleClock68Group2_checked : middleClock68Group2.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock68Group2_row {D : ℕ} (hlo : 31 ≤ D) (hhi : D ≤ 32) :
    Nonempty (MiddleUniformRow middleClock68Group2 D) := by
  interval_cases D
  · exact ⟨⟨37400933659250001027, 78271135631003, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨12466977886416667009, 78271135631003, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock68Group2_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 31 ≤ D) (hhi : D ≤ 32) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 68 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock68Group2_row hlo hhi
  have hm : middleClock68Group2.precision ≤ D := by change 9 ≤ D; omega
  have hprice : 2 ^ middleClock68Group2.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock68Group2.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock68Group2_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock68Group3 : MiddleUniformChart :=
  ⟨68, 0, 2, 2, 4, 27, 11, 101, 1458, [
    ⟨3243, 6, 0, 1, true, 1, 6, true⟩,
    ⟨1623, 5, 0, 1, true, 3, 2, true⟩,
    ⟨3249, 6, 0, 2, true, 3, 4, true⟩,
    ⟨1629, 5, 0, 2, true, 3, 2, true⟩], (5, 1)⟩

private theorem middleClock68Group3_checked : middleClock68Group3.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock68Group3_row {D : ℕ} (hlo : 33 ≤ D) (hhi : D ≤ 34) :
    Nonempty (MiddleUniformRow middleClock68Group3 D) := by
  interval_cases D
  · exact ⟨⟨200920929415040772907, 3784311513334685, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨263738913257915474873, 14902432646445731, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock68Group3_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 33 ≤ D) (hhi : D ≤ 34) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 68 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock68Group3_row hlo hhi
  have hm : middleClock68Group3.precision ≤ D := by change 4 ≤ D; omega
  have hprice : 2 ^ middleClock68Group3.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock68Group3.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock68Group3_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock68Group4 : MiddleUniformChart :=
  ⟨68, 2, 0, 7, 8, 26, 6491, 722, 1458, [
    ⟨184518, 9, 0, 4, false, 1, 9, true⟩,
    ⟨2954241, 13, 0, 2, true, 9, 13, true⟩,
    ⟨103861, 5, 2, 0, true, 10, 2, true⟩], (5, 1)⟩

private theorem middleClock68Group4_checked : middleClock68Group4.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock68Group4_row {D : ℕ} (hlo : 35 ≤ D) (hhi : D ≤ 40) :
    Nonempty (MiddleUniformRow middleClock68Group4 D) := by
  interval_cases D
  · exact ⟨⟨186295606145756100243, 31579614346112300, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨62098535381918700081, 31579614346112300, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨20699511793972900027, 31579614346112300, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨203665107384226183913, 932147426128107026, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨166271004187859669923, 2282999143801099115, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨252188938182188440545, 10388109449839051649, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock68Group4_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 35 ≤ D) (hhi : D ≤ 40) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 68 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock68Group4_row hlo hhi
  have hm : middleClock68Group4.precision ≤ D := by change 8 ≤ D; omega
  have hprice : 2 ^ middleClock68Group4.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock68Group4.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock68Group4_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock67Group1 : MiddleUniformChart :=
  ⟨67, 0, 2, 1, 4, 23, 103, 928, 1458, [
    ⟨14850, 5, 0, 3, true, 1, 5, true⟩], (5, 1)⟩

private theorem middleClock67Group1_checked : middleClock67Group1.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock67Group1_row {D : ℕ} (hlo : 26 ≤ D) (hhi : D ≤ 27) :
    Nonempty (MiddleUniformRow middleClock67Group1 D) := by
  interval_cases D
  · exact ⟨⟨86415771227489060953, 1488455733937, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨77996574605721824627, 4030321562266, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock67Group1_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 26 ≤ D) (hhi : D ≤ 27) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 67 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock67Group1_row hlo hhi
  have hm : middleClock67Group1.precision ≤ D := by change 4 ≤ D; omega
  have hprice : 2 ^ middleClock67Group1.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock67Group1.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock67Group1_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock67Group2 : MiddleUniformChart :=
  ⟨67, 0, 1, 10, 5, 27, 103, 319, 1458, [
    ⟨162648, 10, 0, 4, false, 0, 9, true⟩,
    ⟨325404, 11, 0, 3, true, 10, 11, true⟩,
    ⟨1242, 3, 0, 3, false, 11, 3, true⟩], (3, 1)⟩

private theorem middleClock67Group2_checked : middleClock67Group2.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock67Group2_row {D : ℕ} (hlo : 31 ≤ D) (hhi : D ≤ 32) :
    Nonempty (MiddleUniformRow middleClock67Group2 D) := by
  interval_cases D
  · exact ⟨⟨37400933659250001027, 156542271262006, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨12466977886416667009, 156542271262006, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock67Group2_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 31 ≤ D) (hhi : D ≤ 32) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 67 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock67Group2_row hlo hhi
  have hm : middleClock67Group2.precision ≤ D := by change 5 ≤ D; omega
  have hprice : 2 ^ middleClock67Group2.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock67Group2.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock67Group2_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock67Group3 : MiddleUniformChart :=
  ⟨67, 0, 1, 1, 4, 1, 103, 310, 486, [], (1, 1)⟩

private theorem middleClock67Group3_checked : middleClock67Group3.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock67Group3_row {D : ℕ} (hlo : 33 ≤ D) (hhi : D ≤ 34) :
    Nonempty (MiddleUniformRow middleClock67Group3 D) := by
  interval_cases D
  · exact ⟨⟨53346976825364359979, 2009562460113847, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨116164960668239061945, 13127683593224893, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock67Group3_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 33 ≤ D) (hhi : D ≤ 34) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 67 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock67Group3_row hlo hhi
  have hm : middleClock67Group3.precision ≤ D := by change 4 ≤ D; omega
  have hprice : 2 ^ middleClock67Group3.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock67Group3.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock67Group3_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock67Group4 : MiddleUniformChart :=
  ⟨67, 2, 0, 14, 9, 24, 32665, 3631, 4374, [
    ⟨77445, 7, 0, 2, false, 0, 6, true⟩,
    ⟨154881, 8, 0, 2, false, 2, 3, true⟩,
    ⟨39640914, 16, 0, 4, false, 8, 16, true⟩,
    ⟨4955094, 13, 0, 4, true, 9, 6, true⟩], (12, 0)⟩

private theorem middleClock67Group4_checked : middleClock67Group4.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock67Group4_row {D : ℕ} (hlo : 35 ≤ D) (hhi : D ≤ 40) :
    Nonempty (MiddleUniformRow middleClock67Group4 D) := by
  interval_cases D
  · exact ⟨⟨38721653556079687315, 13127683593224893, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨62098535381918700081, 63159228692224600, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨20699511793972900027, 63159228692224600, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨56091154794549770985, 513443134583221963, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨18697051598183256995, 513443134583221963, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨104614985592512027617, 8618553440621174497, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock67Group4_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 35 ≤ D) (hhi : D ≤ 40) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 67 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock67Group4_row hlo hhi
  have hm : middleClock67Group4.precision ≤ D := by change 9 ≤ D; omega
  have hprice : 2 ^ middleClock67Group4.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock67Group4.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock67Group4_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock66Group1 : MiddleUniformChart :=
  ⟨66, 0, 2, 2, 4, 26, 125, 1127, 1458, [
    ⟨9018, 4, 0, 3, true, 0, 3, true⟩,
    ⟨578178, 10, 0, 4, false, 2, 8, true⟩,
    ⟨288765, 9, 0, 4, false, 10, 9, true⟩], (9, 1)⟩

private theorem middleClock66Group1_checked : middleClock66Group1.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock66Group1_row {D : ℕ} (hlo : 26 ≤ D) (hhi : D ≤ 27) :
    Nonempty (MiddleUniformRow middleClock66Group1 D) := by
  interval_cases D
  · exact ⟨⟨12628794932650854489, 435045639545, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨4209598310883618163, 435045639545, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock66Group1_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 26 ≤ D) (hhi : D ≤ 27) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 66 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock66Group1_row hlo hhi
  have hm : middleClock66Group1.precision ≤ D := by change 4 ≤ D; omega
  have hprice : 2 ^ middleClock66Group1.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock66Group1.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock66Group1_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock66Group2 : MiddleUniformChart :=
  ⟨66, 0, 1, 20, 9, 25, 6281, 18863, 118098, [
    ⟨134137, 7, 2, 0, true, 0, 6, true⟩,
    ⟨67069, 6, 2, 0, true, 3, 2, true⟩,
    ⟨44713, 7, 1, 0, true, 3, 4, true⟩,
    ⟨22357, 6, 1, 0, true, 3, 2, true⟩,
    ⟨3810564, 15, 0, 4, false, 6, 15, true⟩], (14, 0)⟩

private theorem middleClock66Group2_checked : middleClock66Group2.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock66Group2_row {D : ℕ} (hlo : 31 ≤ D) (hhi : D ≤ 32) :
    Nonempty (MiddleUniformRow middleClock66Group2 D) := by
  interval_cases D
  · exact ⟨⟨37400933659250001027, 313084542524012, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨12466977886416667009, 313084542524012, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock66Group2_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 31 ≤ D) (hhi : D ≤ 32) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 66 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock66Group2_row hlo hhi
  have hm : middleClock66Group2.precision ≤ D := by change 9 ≤ D; omega
  have hprice : 2 ^ middleClock66Group2.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock66Group2.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock66Group2_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock66Group3 : MiddleUniformChart :=
  ⟨66, 0, 1, 2, 4, 26, 125, 377, 486, [
    ⟨578178, 10, 0, 4, false, 0, 9, true⟩,
    ⟨288765, 9, 0, 4, false, 10, 9, true⟩], (9, 1)⟩

private theorem middleClock66Group3_checked : middleClock66Group3.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock66Group3_row {D : ℕ} (hlo : 33 ≤ D) (hhi : D ≤ 34) :
    Nonempty (MiddleUniformRow middleClock66Group3 D) := by
  interval_cases D
  · exact ⟨⟨53346976825364359979, 4019124920227694, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨42377984373400855481, 9578185486783217, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock66Group3_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 33 ≤ D) (hhi : D ≤ 34) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 66 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock66Group3_row hlo hhi
  have hm : middleClock66Group3.precision ≤ D := by change 4 ≤ D; omega
  have hprice : 2 ^ middleClock66Group3.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock66Group3.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock66Group3_checked row hphase (by decide) hm hv hshape hprice hbelow

private def middleClock66Group4 : MiddleUniformChart :=
  ⟨66, 2, 0, 28, 9, 23, 6281, 701, 4374, [
    ⟨7461, 6, 0, 2, false, 0, 5, true⟩,
    ⟨14913, 7, 0, 2, false, 2, 3, true⟩,
    ⟨3809106, 15, 0, 4, false, 6, 14, true⟩,
    ⟨476118, 12, 0, 4, true, 9, 6, true⟩], (11, 0)⟩

private theorem middleClock66Group4_checked : middleClock66Group4.Checked :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem middleClock66Group4_row {D : ℕ} (hlo : 35 ≤ D) (hhi : D ≤ 40) :
    Nonempty (MiddleUniformRow middleClock66Group4 D) := by
  interval_cases D
  · exact ⟨⟨38721653556079687315, 26255367186449786, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨62098535381918700081, 126318457384449200, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨20699511793972900027, 126318457384449200, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨56091154794549770985, 1026886269166443926, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨18697051598183256995, 1026886269166443926, by decide, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨30828009297673821153, 5079441422185420193, by decide, by decide, by decide, by decide⟩⟩

private theorem middleClock66Group4_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 35 ≤ D) (hhi : D ≤ 40) (hphase : D = d + 2 ∨ D = d + 3)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 66 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨row⟩ := middleClock66Group4_row hlo hhi
  have hm : middleClock66Group4.precision ≤ D := by change 9 ≤ D; omega
  have hprice : 2 ^ middleClock66Group4.priceExponent * 3 ^ D ≤ 2 ^ (d + middleClock66Group4.clock) :=
    middleUniformCoefficient hlo hhi hphase (by decide)
  exact middleUniformReturn hp hW middleClock66Group4_checked row hphase (by decide) hm hv hshape hprice hbelow

/-- Middle profiles handled by the whole-cofactor comparison charts. -/
def TriplingMiddleUniformProfile (g D : ℕ) : Prop :=
  (g = 71 ∧ ((31 ≤ D ∧ D ≤ 32) ∨ (35 ≤ D ∧ D ≤ 40))) ∨
  ((g = 70 ∨ g = 69) ∧ 31 ≤ D ∧ D ≤ 40) ∨
  (66 ≤ g ∧ g ≤ 68 ∧ ((26 ≤ D ∧ D ≤ 27) ∨ (31 ≤ D ∧ D ≤ 40)))

local instance (g D : ℕ) : Decidable (TriplingMiddleUniformProfile g D) := by
  unfold TriplingMiddleUniformProfile
  infer_instance

private theorem middleUniformShortRows :
    ∀ g : Fin 6, ∀ D : Fin 41, ∀ phase : Bool, 5 ≤ D.val →
      g.val + 66 < triplingUpperEvenHelperThreshold (D.val - 3 + phase.toNat) D.val →
      TriplingMiddleUniformProfile (g.val + 66) D.val := by
  decide

/-- Each still-short middle profile at clocks 66 through 71 belongs to a
checked whole-cofactor chart. -/
theorem triplingMiddleUniformProfile_of_short {g d D : ℕ}
    (hD5 : 5 ≤ D) (hD40 : D ≤ 40) (hphase : D = d + 2 ∨ D = d + 3)
    (hg66 : 66 ≤ g) (hg72 : g < 72) (hshort : g < triplingUpperEvenHelperThreshold d D) :
    TriplingMiddleUniformProfile g D := by
  let clock : Fin 6 := ⟨g - 66, by omega⟩
  have hclock : clock.val + 66 = g := by dsimp [clock]; omega
  rcases hphase with hphase | hphase
  · have hd : D - 3 + true.toNat = d := by simp; omega
    exact hclock ▸ (middleUniformShortRows clock ⟨D, by omega⟩ true hD5
      (by simpa only [hclock, hd] using hshort))
  · have hd : D - 3 + false.toNat = d := by simp; omega
    exact hclock ▸ (middleUniformShortRows clock ⟨D, by omega⟩ false hD5
      (by simpa only [hclock, hd] using hshort))

/-- A normalized whole-cofactor chart covers each selected middle clock. -/
theorem triplingAgreement_of_middleUniformClock {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {g d D u v : ℕ} (hprofile : TriplingMiddleUniformProfile g D)
    (hphase : D = d + 2 ∨ D = d + 3) (hv : Odd v)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  unfold TriplingMiddleUniformProfile at hprofile
  rcases hprofile with ⟨rfl, hD⟩ | ⟨hclock, hlo, hhi⟩ | ⟨hlo, hhi, hD⟩
  · rcases hD with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact middleClock71Group1_return hp hW hlo hhi hphase hv hshape hbelow
    · exact middleClock71Group2_return hp hW hlo hhi hphase hv hshape hbelow
  · rcases hclock with rfl | rfl
    · by_cases hband1 : D ≤ 32
      · exact middleClock70Group1_return hp hW (by omega) (by omega) hphase hv hshape hbelow
      · by_cases hband2 : D ≤ 34
        · exact middleClock70Group2_return hp hW (by omega) (by omega) hphase hv hshape hbelow
        · exact middleClock70Group3_return hp hW (by omega) (by omega) hphase hv hshape hbelow
    · by_cases hband1 : D ≤ 32
      · exact middleClock69Group1_return hp hW (by omega) (by omega) hphase hv hshape hbelow
      · by_cases hband2 : D ≤ 34
        · exact middleClock69Group2_return hp hW (by omega) (by omega) hphase hv hshape hbelow
        · exact middleClock69Group3_return hp hW (by omega) (by omega) hphase hv hshape hbelow
  · interval_cases g
    · by_cases hband1 : D ≤ 27
      · exact middleClock66Group1_return hp hW (by omega) (by omega) hphase hv hshape hbelow
      · by_cases hband2 : D ≤ 32
        · exact middleClock66Group2_return hp hW (by omega) (by omega) hphase hv hshape hbelow
        · by_cases hband3 : D ≤ 34
          · exact middleClock66Group3_return hp hW (by omega) (by omega) hphase hv hshape hbelow
          · exact middleClock66Group4_return hp hW (by omega) (by omega) hphase hv hshape hbelow
    · by_cases hband1 : D ≤ 27
      · exact middleClock67Group1_return hp hW (by omega) (by omega) hphase hv hshape hbelow
      · by_cases hband2 : D ≤ 32
        · exact middleClock67Group2_return hp hW (by omega) (by omega) hphase hv hshape hbelow
        · by_cases hband3 : D ≤ 34
          · exact middleClock67Group3_return hp hW (by omega) (by omega) hphase hv hshape hbelow
          · exact middleClock67Group4_return hp hW (by omega) (by omega) hphase hv hshape hbelow
    · by_cases hband1 : D ≤ 27
      · exact middleClock68Group1_return hp hW (by omega) (by omega) hphase hv hshape hbelow
      · by_cases hband2 : D ≤ 32
        · exact middleClock68Group2_return hp hW (by omega) (by omega) hphase hv hshape hbelow
        · by_cases hband3 : D ≤ 34
          · exact middleClock68Group3_return hp hW (by omega) (by omega) hphase hv hshape hbelow
          · exact middleClock68Group4_return hp hW (by omega) (by omega) hphase hv hshape hbelow

#print axioms triplingAgreement_of_middleUniformClock
#print axioms triplingMiddleUniformProfile_of_short

end CollatzConjecture
