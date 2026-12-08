import Collatz.Ledger.TriplingClockThirtySixShallowMiddle

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 650000

private theorem clock35MiddleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock35PureLanding {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {E v : ℕ} (hE : 1 ≤ E) (hv : Odd v) : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
  simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using
    triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)

private theorem clock35UnequalReferences {t : ℕ} (ht : t = 13 ∨ t = 14) :
    TriplingScaledClockReplay 3 t 0 2 (15 - t) 854 ∧
    TriplingScaledClockReplay 1 t 0 (t - 11) (t - 12) 851 ∧
    TriplingScaledClockReplay 1 (t - 3) 0 (t - 11) (t - 12) 76 ∧
    TriplingScaledClockReplay 0 (t - 3) 0 2 (15 - t) 227 := by
  rcases ht with rfl | rfl <;> decide

/-- The 854/27 and 76/3 lower references can use different clocks.
The first upper arm has the same landing as the second lower arm. -/
theorem triplingPositive_pairedRationalUnequalClocks {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b c d t n v : ℕ} (ht : t = 13 ∨ t = 14)
    (hc : 27 * c = 2 ^ (t + n) * v + 854) (hd : 8 * d + 82 = 9 * c) (hcMod : c % 9 = 1)
    (hcPrice : W c < W b) (hdPrice : W d < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (15 - t + 9 * (2 ^ n * v)) ↔ P (15 - t + 27 * (2 ^ n * v)) := by
  let z := 2 ^ n * v
  have hpow : 2 ^ (t + n) * v = 2 ^ t * z := by rw [pow_add, mul_assoc]
  rw [hpow] at hc
  have htPow : (2 : ℕ) ^ t = 8 * 2 ^ (t - 3) := by
    calc
      2 ^ t = 2 ^ (3 + (t - 3)) := by congr 1; omega
      _ = 8 * 2 ^ (t - 3) := by rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide]
  have hdEq : 3 * d = 2 ^ (t - 3) * z + 76 := by
    rw [htPow, mul_assoc] at hc
    omega
  have hcPos : 0 < c := by omega
  have hdPos : 0 < d := by omega
  have hdMod : d % 9 = 1 := by omega
  have hc' : (27 : ℤ) * (c : ℤ) = 2 ^ t * (z : ℤ) + 854 := by exact_mod_cast hc
  have hd' : (3 : ℤ) * (d : ℤ) = 2 ^ (t - 3) * (z : ℤ) + 76 := by exact_mod_cast hdEq
  have hcl : (3 : ℤ) ^ 3 * (c : ℤ) = 854 + 2 ^ (t + 0 : ℕ) * (z : ℤ) := by norm_num; omega
  have hcu : (3 : ℤ) ^ 1 * ((9 * c - 1 : ℕ) : ℤ) = 851 + 2 ^ (t + 0 : ℕ) * (z : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]
    push_cast
    omega
  have hdl : (3 : ℤ) ^ 1 * (d : ℤ) = 76 + 2 ^ (t - 3 + 0 : ℕ) * (z : ℤ) := by norm_num; omega
  have hdu : (3 : ℤ) ^ 0 * ((9 * d - 1 : ℕ) : ℤ) = 227 + 2 ^ (t - 3 + 0 : ℕ) * ((3 * z : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * d)]
    push_cast
    simp only [Nat.add_zero, one_mul]
    rw [show (2 : ℤ) ^ (t - 3) * (3 * (z : ℤ)) = 3 * (2 ^ (t - 3) * (z : ℤ)) by ring]
    omega
  obtain ⟨hLc, hUc, hLd, hUd⟩ := clock35UnequalReferences ht
  have hL := triplingRationalReplay_scaled (by decide : 0 ≤ 3) hcl hLc.1 hLc.2
  have hU := triplingRationalReplay_scaled (by decide : 0 ≤ 1) hcu hUc.1 hUc.2
  have hM := triplingRationalReplay_scaled (by decide : 0 ≤ 1) hdl hLd.1 hLd.2
  have hR := triplingRationalReplay_scaled (by decide : 0 ≤ 0) hdu hUd.1 hUd.2
  simp only [pow_zero, one_mul, show (3 : ℕ) ^ 2 = 9 by decide] at hL hU hM hR
  rw [← mul_assoc, show (9 : ℕ) * 3 = 27 by decide] at hR
  have hjoin := (clock35MiddleLabel hp hU).trans (clock35MiddleLabel hp hM).symm
  exact (clock35MiddleLabel hp hL).symm.trans ((hbelow c hcPos hcMod hcPrice).trans
    (hjoin.trans ((hbelow d hdPos hdMod hdPrice).trans (clock35MiddleLabel hp hR))))

private def clock35CommonLightSteps : List EarlySignedStep :=
  [⟨5510115, 15, 0, 2, true, 1, 15, false⟩,
   ⟨43048, 8, 0, 0, true, 15, 8, false⟩]

private theorem clock35PureOneChecked :
    earlySignedCheck ⟨2 ^ 14 * 997, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 997 4374 3 0 1)
      0 (12, 1) (triplingDividedCofactorArm 997 4374 1 0 1)
      [⟨680670, 12, 0, 3, false, 1, 12, false⟩,
       ⟨680673, 12, 0, 1, true, 11, 11, false⟩] = true := by decide

private theorem clock35OneTwoChecked :
    earlySignedCheck ⟨2 ^ 14 * 997, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 997 4374 9 0 1)
      0 (12, 1) (triplingDividedCofactorArm 997 4374 3 0 1)
      [⟨5445234, 15, 0, 2, false, 1, 15, false⟩,
       ⟨680644, 12, 0, 0, false, 14, 11, false⟩] = true := by decide

private theorem clock35TwoThreeChecked :
    earlySignedCheck ⟨2 ^ 14 * 997, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 997 4374 27 0 1)
      0 (9, 1) (triplingDividedCofactorArm 997 4374 9 0 1)
      [⟨85078, 9, 0, 0, false, 1, 9, false⟩] = true := by decide

private theorem clock35ThreeMixedChecked :
    earlySignedCheck ⟨2 ^ 14 * 997, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 997 4374 243 2 1)
      0 (10, 0) (triplingDividedCofactorArm 997 4374 27 0 1)
      [⟨1020934, 11, 1, 0, false, 1, 11, false⟩] = true := by decide

private theorem clock35D15Checked :
    earlySignedCheck ⟨2 ^ 19 * 27241, 2 ^ 19 * 118098⟩ (triplingDividedCofactorArm 27241 118098 1 5 3)
      0 (0, 0) (triplingDividedCofactorArm 27241 118098 1 0 1)
      (clock35CommonLightSteps ++
        [⟨172125, 10, 0, 4, true, 8, 10, true⟩,
         ⟨5511024, 15, 0, 3, false, 10, 15, false⟩,
         ⟨9082, 1, 3, 0, true, 15, 1, true⟩]) = true := by decide

private theorem clock35D19Checked :
    earlySignedCheck ⟨2 ^ 14 * 997, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 997 4374 27 13 1)
      0 (13, 1) (triplingDividedCofactorArm 997 4374 1 0 1)
      [⟨2723385, 14, 0, 1, true, 1, 14, false⟩,
       ⟨382978, 8, 2, 0, true, 14, 8, false⟩,
       ⟨1361700, 13, 0, 2, true, 8, 13, false⟩] = true := by decide

private theorem clock35CommonChecked :
    earlySignedCheck ⟨2 ^ 17 * 27241, 2 ^ 17 * 118098⟩ (triplingDividedCofactorArm 27241 118098 1 461 729)
      0 (4, 1) (triplingDividedCofactorArm 27241 118098 1 0 1)
      (clock35CommonLightSteps ++
        [⟨172125, 10, 0, 4, true, 8, 10, true⟩,
         ⟨2700, 4, 0, 3, true, 10, 4, true⟩]) = true := by decide

private theorem clock35D22Checked :
    earlySignedCheck ⟨2 ^ 17 * 145339, 2 ^ 17 * 354294⟩ (triplingDividedCofactorArm 145339 354294 1 29 27)
      0 (4, 1) (triplingDividedCofactorArm 145339 354294 1 0 1)
      [⟨689014, 8, 2, 0, false, 1, 8, false⟩,
       ⟨9799308, 15, 0, 2, true, 8, 15, false⟩,
       ⟨2449953, 13, 0, 3, true, 15, 13, false⟩,
       ⟨14356, 4, 1, 0, true, 13, 4, true⟩] = true := by decide

private theorem clock35D23Checked :
    earlySignedCheck ⟨2 ^ 17 * 5105455, 2 ^ 17 * 9565938⟩ (triplingDividedCofactorArm 5105455 9565938 1 1433 243)
      0 (10, 1) (triplingDividedCofactorArm 5105455 9565938 1 461 729)
      [⟨796878, 11, 0, 4, true, 1, 11, true⟩,
       ⟨49816, 7, 0, 0, false, 11, 7, true⟩,
       ⟨398523, 10, 0, 1, false, 7, 10, true⟩] = true := by decide

private theorem clock35D25Checked :
    earlySignedCheck ⟨2 ^ 17 * 14671393, 2 ^ 17 * 28697814⟩ (triplingDividedCofactorArm 14671393 28697814 1 9938 2187)
      0 (5, 1) (triplingDividedCofactorArm 14671393 28697814 1 461 729)
      [⟨763290, 11, 0, 3, true, 1, 11, true⟩,
       ⟨1526607, 12, 0, 4, true, 11, 12, true⟩,
       ⟨763344, 11, 0, 4, true, 12, 11, true⟩,
       ⟨11934, 5, 0, 3, false, 11, 5, true⟩] = true := by decide

private def clock35LowerOffset (D : ℕ) : ℕ :=
  if D = 14 then 2 else if D = 15 then 5 else if D = 19 then 13 else
    if D = 20 ∨ D = 21 then 461 else if D = 22 then 29 else
      if D = 23 ∨ D = 24 then 1433 else if D = 25 then 9938 else 1

private def clock35LowerExcess (D : ℕ) : ℕ :=
  if D = 15 ∨ 20 ≤ D then 0 else if D = 14 then 5 else if D = 13 then 4 else
    if D = 16 ∨ D = 17 then 1 else if D = 18 then 2 else 3

private def clock35LowerDenominatorExponent (D : ℕ) : ℕ :=
  if D = 15 then 1 else if D = 20 ∨ D = 21 then 6 else if D = 22 then 3 else
    if D = 23 ∨ D = 24 then 5 else if D = 25 then 7 else 0

def triplingClockThirtyFiveShallowMiddlePrice (D : ℕ) : ℕ :=
  if D = 15 then 2 ^ 19 else if 20 ≤ D then 2 ^ 17 else 2 ^ 14

private theorem clock35Reference : ∀ D : Fin 26, 11 ≤ D.val →
    clock35LowerDenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 35 (clock35LowerDenominatorExponent D.val)
        (clock35LowerExcess D.val) (clock35LowerOffset D.val) 1 := by decide

theorem triplingClockThirtyFiveShallowMiddleLanding {D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 35 * v) :
    shortcutStep^[35] u = (clock35LowerOffset D + 3 ^ clock35LowerExcess D * v) /
      3 ^ clock35LowerDenominatorExponent D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (35 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock35Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock35Budget : ∀ D : Fin 26, 11 ≤ D.val →
    3 ^ D.val * triplingClockThirtyFiveShallowMiddlePrice D.val ≤ 2 ^ (D.val - 3 + 35) := by decide

private theorem clock35Price {d D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 35 * v) :
    triplingClockThirtyFiveShallowMiddlePrice D * v ≤ 2 ^ d * u := by
  have hcoeff := (clock35Budget ⟨D, by omega⟩ hmin).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 35 ≤ d + 35))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 35) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock35ShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (hres : v % 4374 = 997)
    (hwide : 15 ≤ D → v % 118098 = 27241) (h22res : D = 22 → v % 354294 = 145339)
    (h23res : 23 ≤ D → v % 9565938 = 5105455) (h25res : D = 25 → v % 28697814 = 14671393)
    (hprice : triplingClockThirtyFiveShallowMiddlePrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((clock35LowerOffset D + 3 ^ clock35LowerExcess D * v) / 3 ^ clock35LowerDenominatorExponent D) := by
  by_cases h15 : D = 15
  · subst D
    have hraw : 2 ^ 19 * v ≤ b := by
      simpa only [triplingClockThirtyFiveShallowMiddlePrice, ite_true] using hprice
    norm_num [clock35LowerOffset, clock35LowerExcess, clock35LowerDenominatorExponent]
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 5] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock35D15Checked (hwide (by decide)) hraw hbelow
  by_cases hlate : 20 ≤ D
  · have hb : 2 ^ 17 * v ≤ b := by
      simpa only [triplingClockThirtyFiveShallowMiddlePrice, ite_eq_right h15, ite_eq_left hlate] using hprice
    have hy : P v ↔ P ((461 + v) / 729) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 461] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock35CommonChecked (hwide (by omega)) hb hbelow
    have h22 (h : D = 22) : P v ↔ P ((29 + v) / 27) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 29] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock35D22Checked (h22res h) hb hbelow
    have hmid (h : 23 ≤ D) : P v ↔ P ((1433 + v) / 243) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 461, Nat.add_comm v 1433] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock35D23Checked (h23res h) hb hbelow
    have hend (h : D = 25) : P v ↔ P ((9938 + v) / 2187) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 461, Nat.add_comm v 9938] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock35D25Checked (h25res h) hb hbelow
    interval_cases D <;> norm_num [clock35LowerOffset, clock35LowerExcess, clock35LowerDenominatorExponent]
    all_goals first | exact hy | exact h22 rfl | exact hmid (by decide) | exact hend rfl
  have hb : 2 ^ 14 * v ≤ b := by
    simpa only [triplingClockThirtyFiveShallowMiddlePrice, ite_eq_right h15, ite_eq_right hlate] using hprice
  have h1 : P v ↔ P (3 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock35PureOneChecked hres hb hbelow
  have h2 : P v ↔ P (9 * v) := h1.trans (by
    simpa only [add_zero, Nat.div_one] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock35OneTwoChecked hres hb hbelow)
  have h3 : P v ↔ P (27 * v) := h2.trans (by
    simpa only [add_zero, Nat.div_one] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock35TwoThreeChecked hres hb hbelow)
  have hm : P v ↔ P (2 + 243 * v) := h3.trans (by
    simpa only [add_zero, Nat.div_one, Nat.add_comm (243 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock35ThreeMixedChecked hres hb hbelow)
  have h19 : P v ↔ P (13 + 27 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (27 * v) 13] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock35D19Checked hres hb hbelow
  have hP0 : P v ↔ P (1 + 3 * v) := by
    simpa using (clock35PureLanding hp (E := 1) (by decide) hv).symm
  have hP1 : P v ↔ P (1 + 9 * v) := h1.trans (by
    simpa using (clock35PureLanding hp (E := 2) (by decide) hv).symm)
  have hP2 : P v ↔ P (1 + 27 * v) := h2.trans (by
    simpa using (clock35PureLanding hp (E := 3) (by decide) hv).symm)
  have hP3 : P v ↔ P (1 + 81 * v) := h3.trans (by
    simpa using (clock35PureLanding hp (E := 4) (by decide) hv).symm)
  have hDle : D ≤ 19 := by omega
  interval_cases D <;> norm_num [clock35LowerOffset, clock35LowerExcess, clock35LowerDenominatorExponent]
  all_goals first | exact hP0 | exact hP1 | exact hP2 | exact hP3 | exact hm | exact h19 | exact (h15 rfl).elim

theorem triplingAgreement_of_clockThirtyFiveShallowMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 11 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 35 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 35 * v by positivity)) hshape
  have hres : v % 4374 = 997 :=
    triplingUpperCofactorResidue (m := 7) (r := 997) (by omega) (by decide) hshape hv (by decide)
  have hwide (h : 15 ≤ D) : v % 118098 = 27241 :=
    triplingUpperCofactorResidue (m := 10) (r := 27241) (by omega) (by decide) hshape hv (by decide)
  have h22res (h : D = 22) : v % 354294 = 145339 :=
    triplingUpperCofactorResidue (m := 11) (r := 145339) (by omega) (by decide) hshape hv (by decide)
  have h23res (h : 23 ≤ D) : v % 9565938 = 5105455 :=
    triplingUpperCofactorResidue (m := 14) (r := 5105455) (by omega) (by decide) hshape hv (by decide)
  have h25res (h : D = 25) : v % 28697814 = 14671393 :=
    triplingUpperCofactorResidue (m := 15) (r := 14671393) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock35MiddleLabel hp (shortcutFork_halvings d u)).trans
    (clock35MiddleLabel hp (triplingClockThirtyFiveShallowMiddleLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 35) hphase hshape
  have hcmp := clock35ShallowComparison hp hW hDlo hDhi hv hres hwide h22res h23res h25res
    (clock35Price hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingPositive_pairedRationalUnequalClocks
#print axioms triplingClockThirtyFiveShallowMiddleLanding
#print axioms triplingAgreement_of_clockThirtyFiveShallowMiddle

end CollatzConjecture
