import Collatz.Ledger.TriplingClockThirtyOneShallowMiddle

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 650000

private theorem clock30MiddleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- After the upper reference reaches zero in three steps, the signed
ninefold helper can use any certifiable lower reference clock. -/
theorem triplingAgreement_of_signedNineReference {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b c H k E A v : ℕ} (hH : 3 ≤ H) (hk : k ≤ 4)
    (hc : 81 * c + 1 = 2 ^ H * v) (hL : TriplingScaledClockReplay 4 H k E A (-1))
    (hmod : c % 9 = 1) (hprice : W c < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((A + 3 ^ E * v) / 3 ^ k) := by
  let z := 2 ^ (H - 3) * v
  have hcPos : 0 < c := by omega
  have hpow : 2 ^ H * v = 2 ^ 3 * z := by
    calc
      2 ^ H * v = 2 ^ (3 + (H - 3)) * v := by rw [show 3 + (H - 3) = H by omega]
      _ = 2 ^ 3 * z := by rw [pow_add, mul_assoc]
  have hcl : (81 : ℤ) * (c : ℤ) + 1 = 2 ^ H * (v : ℤ) := by exact_mod_cast hc
  have hl : (3 : ℤ) ^ 4 * (c : ℤ) = -1 + 2 ^ (H + 0) * (v : ℤ) := by norm_num; omega
  have hcU : (81 : ℤ) * (c : ℤ) + 1 = 8 * (z : ℤ) := by exact_mod_cast hc.trans hpow
  have hr : (3 : ℤ) ^ 2 * ((9 * c - 1 : ℕ) : ℤ) = -10 + 2 ^ (3 + 0 : ℕ) * (z : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]
    push_cast
    omega
  have hlow := triplingRationalReplay_scaled hk hl hL.1 hL.2
  have hleft : shortcutStep^[H] c = (A + 3 ^ E * v) / 3 ^ k := by
    rw [← hlow, Nat.mul_div_cancel_left _ (by positivity)]
  have hright := triplingRationalReplay_scaled (m := 2) (k := 0) (g := 3) (E := 0)
    (A := 0) (a := -10) (by decide) hr (by decide) (by decide)
  simp only [pow_zero, one_mul, zero_add] at hright
  have hu := (clock30MiddleLabel hp hright).trans (clock30MiddleLabel hp (shortcutFork_halvings (H - 3) v))
  exact hu.symm.trans ((hbelow c hcPos hmod hprice).symm.trans (clock30MiddleLabel hp hleft))

theorem triplingAgreement_of_signedNineAtThree {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b c v : ℕ} (hc : 81 * c + 1 = 8 * v)
    (hmod : c % 9 = 1) (hprice : W c < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((7 + v) / 3) := by
  simpa only [pow_zero, pow_one, one_mul] using
    triplingAgreement_of_signedNineReference hp (H := 3) (k := 1) (E := 0) (A := 7)
      (by decide) (by decide) hc (by decide) hmod hprice hbelow

private def clock30LateSharedSteps : List EarlySignedStep :=
  [⟨274914, 9, 0, 4, false, 1, 9, true⟩,
   ⟨4296, 3, 0, 1, true, 9, 3, true⟩]

private theorem clock30MinusOneZeroChecked :
    earlySignedCheck ⟨2 ^ 14 * 3473, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 3473 4374 9 2 1)
      0 (3, 0) (triplingDividedCofactorArm 3473 4374 3 2 1)
      [⟨9262, 4, 0, 0, false, 0, 3, false⟩] = true := by decide

private theorem clock30ZeroPureOneChecked :
    earlySignedCheck ⟨2 ^ 14 * 3473, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 3473 4374 3 0 1)
      0 (13, 1) (triplingDividedCofactorArm 3473 4374 9 2 1)
      [⟨4741929, 13, 0, 3, false, 0, 12, false⟩] = true := by decide

private theorem clock30MinusOneDividedChecked :
    earlySignedCheck ⟨2 ^ 14 * 12221, 2 ^ 14 * 13122⟩ (triplingDividedCofactorArm 12221 13122 1 1 9)
      0 (9, 0) (triplingDividedCofactorArm 12221 13122 3 2 1)
      [⟨695250, 10, 0, 3, true, 0, 9, false⟩] = true := by decide

private theorem clock30MixedMinusOneChecked :
    earlySignedCheck ⟨2 ^ 14 * 3473, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 3473 4374 3 2 1)
      0 (11, 1) (triplingDividedCofactorArm 3473 4374 1 0 1)
      [⟨148195, 8, 0, 0, false, 1, 8, false⟩,
       ⟨10670050, 11, 2, 0, false, 8, 11, false⟩,
       ⟨9484482, 14, 0, 1, true, 11, 14, false⟩,
       ⟨2371122, 12, 0, 2, true, 14, 12, false⟩,
       ⟨1185606, 11, 0, 2, true, 12, 11, false⟩] = true := by decide

private theorem clock30D18Checked :
    earlySignedCheck ⟨2 ^ 14 * 3473, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 3473 4374 1 3 1)
      0 (12, 1) (triplingDividedCofactorArm 3473 4374 1 0 1)
      [⟨9261, 4, 0, 3, true, 1, 4, false⟩,
       ⟨74142, 7, 0, 3, false, 4, 7, false⟩,
       ⟨2372580, 12, 0, 2, true, 7, 12, false⟩] = true := by decide

private theorem clock30D19Checked :
    earlySignedCheck ⟨2 ^ 14 * 222173, 2 ^ 14 * 1062882⟩ (triplingDividedCofactorArm 222173 1062882 1 13 3)
      0 (15, 1) (triplingDividedCofactorArm 222173 1062882 1 0 1)
      [⟨21943, 4, 2, 0, true, 1, 4, false⟩,
       ⟨4993410, 15, 0, 1, true, 4, 15, false⟩,
       ⟨4993416, 15, 0, 2, true, 15, 15, false⟩] = true := by decide

private theorem clock30CommonChecked :
    earlySignedCheck ⟨2 ^ 12 * 5536583, 2 ^ 12 * 9565938⟩ (triplingDividedCofactorArm 5536583 9565938 1 3088 2187)
      0 (9, 1) (triplingDividedCofactorArm 5536583 9565938 1 0 1)
      [⟨546823, 4, 4, 0, true, 1, 4, false⟩,
       ⟨6912921, 14, 0, 1, true, 4, 14, false⟩,
       ⟨216030, 9, 0, 1, true, 14, 9, false⟩,
       ⟨864198, 11, 0, 2, true, 9, 11, false⟩,
       ⟨216054, 9, 0, 3, true, 11, 9, true⟩] = true := by decide

private theorem clock30D21Checked :
    earlySignedCheck ⟨2 ^ 12 * 2347937, 2 ^ 12 * 3188646⟩ (triplingDividedCofactorArm 2347937 3188646 1 901 6561)
      0 (3, 1) (triplingDividedCofactorArm 2347937 3188646 1 3088 2187)
      clock30LateSharedSteps = true := by decide

private theorem clock30D22Checked :
    earlySignedCheck ⟨2 ^ 12 * 2347937, 2 ^ 12 * 3188646⟩ (triplingDividedCofactorArm 2347937 3188646 1 658 243)
      0 (5, 1) (triplingDividedCofactorArm 2347937 3188646 1 3088 2187)
      (clock30LateSharedSteps ++ [⟨17181, 5, 0, 2, false, 3, 5, true⟩]) = true := by decide

private theorem clock30D23Checked :
    earlySignedCheck ⟨2 ^ 12 * 5536583, 2 ^ 12 * 9565938⟩ (triplingDividedCofactorArm 5536583 9565938 1 40267 6561)
      0 (6, 1) (triplingDividedCofactorArm 5536583 9565938 1 3088 2187)
      [⟨54027, 7, 0, 4, true, 1, 7, true⟩,
       ⟨27054, 6, 0, 4, true, 7, 6, true⟩] = true := by decide

private theorem clock30D25Checked :
    earlySignedCheck ⟨2 ^ 12 * 569926925, 2 ^ 12 * 774840978⟩ (triplingDividedCofactorArm 569926925 774840978 1 132121 177147)
      0 (15, 1) (triplingDividedCofactorArm 569926925 774840978 1 3088 2187)
      [⟨8785260, 14, 0, 4, true, 1, 14, true⟩,
       ⟨68637, 7, 0, 1, false, 14, 7, true⟩,
       ⟨926605, 6, 3, 0, false, 7, 6, true⟩,
       ⟨17571168, 15, 0, 4, true, 6, 15, true⟩] = true := by decide

private theorem clock30D15Checked :
    earlySignedCheck ⟨2 ^ 14 * 2347937, 2 ^ 14 * 3188646⟩ (triplingDividedCofactorArm 2347937 3188646 1 91 81)
      0 (13, 1) (triplingDividedCofactorArm 2347937 3188646 1 0 1)
      [⟨9894187, 11, 2, 0, true, 1, 11, false⟩,
       ⟨4947094, 10, 2, 0, true, 11, 10, false⟩,
       ⟨4397418, 13, 0, 2, true, 10, 13, false⟩] = true := by decide

private def clock30LowerOffset (D : ℕ) : ℕ :=
  if D = 14 ∨ D = 16 ∨ D = 17 then 1 else if D = 15 then 91 else
    if D = 18 then 3 else if D = 19 then 13 else if D = 20 then 3088 else if D = 21 then 901 else
    if D = 22 then 658 else if D = 23 ∨ D = 24 then 40267 else if D = 25 then 132121 else 2

private def clock30LowerExcess (D : ℕ) : ℕ :=
  if 15 ≤ D then 0 else if D = 13 ∨ D = 14 then 2 else 1

private def clock30LowerDenominatorExponent (D : ℕ) : ℕ :=
  if D = 15 then 4 else if D = 16 ∨ D = 17 then 2 else if D = 19 then 1 else if D = 20 then 7 else
    if D = 21 ∨ D = 23 ∨ D = 24 then 8 else if D = 22 then 5 else if D = 25 then 11 else 0

def triplingClockThirtyShallowMiddlePrice (D : ℕ) : ℕ :=
  if 20 ≤ D then 2 ^ 12 else 2 ^ 14

private theorem clock30Reference : ∀ D : Fin 26, 11 ≤ D.val →
    clock30LowerDenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 30 (clock30LowerDenominatorExponent D.val)
        (clock30LowerExcess D.val) (clock30LowerOffset D.val) 1 := by decide

theorem triplingClockThirtyShallowMiddleLanding {D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 30 * v) :
    shortcutStep^[30] u = (clock30LowerOffset D + 3 ^ clock30LowerExcess D * v) /
      3 ^ clock30LowerDenominatorExponent D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (30 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock30Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock30Budget : ∀ D : Fin 26, 11 ≤ D.val →
    3 ^ D.val * triplingClockThirtyShallowMiddlePrice D.val ≤ 2 ^ (D.val - 3 + 30) := by decide

private theorem clock30Price {d D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 30 * v) :
    triplingClockThirtyShallowMiddlePrice D * v ≤ 2 ^ d * u := by
  have hcoeff := (clock30Budget ⟨D, by omega⟩ hmin).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 30 ≤ d + 30))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 30) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock30ShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (h8 : v % 13122 = 12221)
    (h13res : 15 ≤ D → v % 3188646 = 2347937) (h14res : 20 ≤ D → v % 9565938 = 5536583)
    (h18res : D = 25 → v % 774840978 = 569926925) (hprice : triplingClockThirtyShallowMiddlePrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((clock30LowerOffset D + 3 ^ clock30LowerExcess D * v) / 3 ^ clock30LowerDenominatorExponent D) := by
  by_cases hlate : 20 ≤ D
  · have hb : 2 ^ 12 * v ≤ b := by simpa only [triplingClockThirtyShallowMiddlePrice, ite_eq_left hlate] using hprice
    have h13 := h13res (by omega : 15 ≤ D)
    have h14 := h14res hlate
    have hy : P v ↔ P ((3088 + v) / 2187) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 3088] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock30CommonChecked h14 hb hbelow
    have h21 : P v ↔ P ((901 + v) / 6561) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 3088, Nat.add_comm v 901] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock30D21Checked h13 hb hbelow
    have h22 : P v ↔ P ((658 + v) / 243) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 3088, Nat.add_comm v 658] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock30D22Checked h13 hb hbelow
    have hmid : P v ↔ P ((40267 + v) / 6561) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 3088, Nat.add_comm v 40267] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock30D23Checked h14 hb hbelow
    have hend (h : D = 25) : P v ↔ P ((132121 + v) / 177147) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 3088, Nat.add_comm v 132121] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock30D25Checked (h18res h) hb hbelow
    interval_cases D <;> norm_num [clock30LowerOffset, clock30LowerExcess, clock30LowerDenominatorExponent]
    all_goals first | exact hy | exact h21 | exact h22 | exact hmid | exact hend rfl
  have hb : 2 ^ 14 * v ≤ b := by simpa only [triplingClockThirtyShallowMiddlePrice, ite_eq_right hlate] using hprice
  have hres : v % 4374 = 3473 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 4374 ∣ 13122), h8]
  have h15 (h : 15 ≤ D) : P v ↔ P ((91 + v) / 81) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 91] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock30D15Checked (h13res h) hb hbelow
  have hm : P v ↔ P (2 + 3 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (3 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock30MixedMinusOneChecked hres hb hbelow
  have h0 : P v ↔ P (2 + 9 * v) := hm.trans (by
    simpa only [Nat.div_one, Nat.add_comm (3 * v) 2, Nat.add_comm (9 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock30MinusOneZeroChecked hres hb hbelow)
  have h1 : P v ↔ P (3 * v) := h0.trans (by
    simpa only [add_zero, Nat.div_one, Nat.add_comm (9 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock30ZeroPureOneChecked hres hb hbelow)
  have h14 : P v ↔ P (1 + 9 * v) := h1.trans (by
    simpa [triplingMixedPhaseLabel] using
      (triplingRationalBridgePhase hp (X := v) (n := 0) (E := 2) (i := 1) hv (by decide)).symm)
  have h16 : P v ↔ P ((1 + v) / 9) := hm.trans (by
    simpa only [one_mul, Nat.div_one, Nat.add_comm (3 * v) 2, Nat.add_comm v 1] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock30MinusOneDividedChecked h8 hb hbelow)
  have h18 : P v ↔ P (3 + v) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 3] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock30D18Checked hres hb hbelow
  have h19 (h : 15 ≤ D) : P v ↔ P ((13 + v) / 3) := by
    have h12 : v % 1062882 = 222173 := by
      rw [← Nat.mod_mod_of_dvd v (by decide : 1062882 ∣ 3188646), h13res h]
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 13] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock30D19Checked h12 hb hbelow
  have hDle : D ≤ 19 := by omega
  interval_cases D <;> norm_num [clock30LowerOffset, clock30LowerExcess, clock30LowerDenominatorExponent]
  all_goals first | exact hm | exact h0 | exact h14 | exact h15 (by decide) | exact h16 | exact h18 | exact h19 (by decide)

theorem triplingAgreement_of_clockThirtyShallowMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 11 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 30 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 30 * v by positivity)) hshape
  have h8 : v % 13122 = 12221 :=
    triplingUpperCofactorResidue (m := 8) (r := 12221) (by omega) (by decide) hshape hv (by decide)
  have h13res (h : 15 ≤ D) : v % 3188646 = 2347937 :=
    triplingUpperCofactorResidue (m := 13) (r := 2347937) (by omega) (by decide) hshape hv (by decide)
  have h14res (h : 20 ≤ D) : v % 9565938 = 5536583 :=
    triplingUpperCofactorResidue (m := 14) (r := 5536583) (by omega) (by decide) hshape hv (by decide)
  have h18res (h : D = 25) : v % 774840978 = 569926925 :=
    triplingUpperCofactorResidue (m := 18) (r := 569926925) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock30MiddleLabel hp (shortcutFork_halvings d u)).trans
    (clock30MiddleLabel hp (triplingClockThirtyShallowMiddleLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 30) hphase hshape
  have hcmp := clock30ShallowComparison hp hW hDlo hDhi hv h8 h13res h14res h18res
    (clock30Price hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingAgreement_of_signedNineReference
#print axioms triplingAgreement_of_signedNineAtThree
#print axioms triplingClockThirtyShallowMiddleLanding
#print axioms triplingAgreement_of_clockThirtyShallowMiddle

end CollatzConjecture
