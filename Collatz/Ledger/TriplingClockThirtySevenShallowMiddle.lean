import Collatz.Ledger.TriplingClockThirtyEightShallowMiddle

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 650000

private theorem clock37MiddleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock37PureLanding {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {E v : ℕ} (hE : 1 ≤ E) (hv : Odd v) : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
  simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using
    triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)

/-- The lower reference pair 154/81 and 163/9 advances a positive phase.
Their corresponding upper references 145/9 and 162 share a lifted iterate. -/
theorem triplingPositive_phaseNext_fromPairedRational {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b c n v : ℕ} (hv : Odd v)
    (hc : 81 * c = 2 ^ (13 + n) * v + 154) (hmod : c % 9 = 1)
    (hcPrice : W c < W b) (hdPrice : W (9 * c + 1) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel v (n / 2 + 1) (n % 2)) ↔
      P (triplingMixedPhaseLabel v (n / 2 + 2) (n % 2)) := by
  let z := 2 ^ n * v
  let d := 9 * c + 1
  have hpow : 2 ^ (13 + n) * v = 2 ^ 13 * z := by rw [pow_add, mul_assoc]
  rw [hpow] at hc
  have hcPos : 0 < c := by omega
  have hdPos : 0 < d := by dsimp [d]; positivity
  have hdMod : d % 9 = 1 := by dsimp [d]; omega
  have hc' : (81 : ℤ) * (c : ℤ) = 8192 * (z : ℤ) + 154 := by exact_mod_cast hc
  have hcl : (3 : ℤ) ^ 4 * (c : ℤ) = 154 + 2 ^ (13 + 0 : ℕ) * (z : ℤ) := by norm_num; omega
  have hcu : (3 : ℤ) ^ 2 * ((9 * c - 1 : ℕ) : ℤ) = 145 + 2 ^ (13 + 0 : ℕ) * (z : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]
    push_cast
    omega
  have hdl : (3 : ℤ) ^ 2 * (d : ℤ) = 163 + 2 ^ (13 + 0 : ℕ) * (z : ℤ) := by
    dsimp [d]
    omega
  have hdu : (3 : ℤ) ^ 0 * ((9 * d - 1 : ℕ) : ℤ) = 162 + 2 ^ (13 + 0 : ℕ) * (z : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * d)]
    dsimp [d]
    omega
  have hL := triplingRationalReplay_scaled (m := 4) (k := 0) (g := 13) (E := 2)
    (A := 1) (a := 154) (by decide) hcl (by decide) (by decide)
  have hR := triplingRationalReplay_scaled (m := 2) (k := 0) (g := 13) (E := 3)
    (A := 1) (a := 163) (by decide) hdl (by decide) (by decide)
  have hU := triplingRationalReplay_scaled (m := 2) (k := 0) (g := 13) (E := 5)
    (A := 5) (a := 145) (by decide) hcu (by decide) (by decide)
  have hV := triplingRationalReplay_scaled (m := 0) (k := 0) (g := 13) (E := 5)
    (A := 5) (a := 162) (by decide) hdu (by decide) (by decide)
  simp only [pow_zero, one_mul] at hL hR hU hV
  have hpL : P (1 + 3 ^ 2 * z) ↔ P (triplingMixedPhaseLabel v (n / 2 + 1) (n % 2)) := by
    convert triplingRationalBridgePhase hp (X := v) (n := n) (E := 2) (i := n / 2 + 1) hv (by omega)
      using 2
    dsimp [z]
    ring
  have hpR : P (1 + 3 ^ 3 * z) ↔ P (triplingMixedPhaseLabel v (n / 2 + 2) (n % 2)) := by
    convert triplingRationalBridgePhase hp (X := v) (n := n) (E := 3) (i := n / 2 + 2) hv (by omega)
      using 2
    dsimp [z]
    ring
  have hleft := (clock37MiddleLabel hp hL).trans hpL
  have hright := (clock37MiddleLabel hp hR).trans hpR
  have hupper := (clock37MiddleLabel hp hU).trans (clock37MiddleLabel hp hV).symm
  exact hleft.symm.trans ((hbelow c hcPos hmod hcPrice).trans
    (hupper.trans ((hbelow d hdPos hdMod hdPrice).symm.trans hright)))

private theorem clock37PureOneChecked :
    earlySignedCheck ⟨2 ^ 14 * 2983, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 2983 4374 3 0 1)
      0 (11, 1) (triplingDividedCofactorArm 2983 4374 1 0 1)
      [⟨1018197, 11, 0, 3, true, 0, 10, false⟩] = true := by decide

private theorem clock37OneTwoChecked :
    earlySignedCheck ⟨2 ^ 14 * 2983, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 2983 4374 9 0 1)
      0 (14, 1) (triplingDividedCofactorArm 2983 4374 3 0 1)
      [⟨8145630, 14, 0, 3, false, 1, 14, false⟩,
       ⟨8145633, 14, 0, 1, true, 13, 13, false⟩] = true := by decide

private theorem clock37ThreeFourChecked :
    earlySignedCheck ⟨2 ^ 14 * 2983, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 2983 4374 81 0 1)
      0 (11, 1) (triplingDividedCofactorArm 2983 4374 27 0 1)
      [⟨1018198, 11, 0, 0, false, 1, 11, false⟩] = true := by decide

private theorem clock37FourMixedChecked :
    earlySignedCheck ⟨2 ^ 14 * 2983, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 2983 4374 729 2 1)
      0 (12, 0) (triplingDividedCofactorArm 2983 4374 81 0 1)
      [⟨12218374, 13, 1, 0, false, 1, 13, false⟩] = true := by decide

private theorem clock37TwoThreeChecked :
    earlySignedCheck ⟨2 ^ 14 * 2983, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 2983 4374 27 0 1)
      0 (9, 1) (triplingDividedCofactorArm 2983 4374 9 0 1)
      [⟨4072834, 13, 0, 0, false, 1, 13, false⟩,
       ⟨1018207, 11, 0, 0, false, 13, 11, false⟩,
       ⟨763651, 9, 1, 0, false, 11, 9, false⟩] = true := by decide

private theorem clock37D15Checked :
    earlySignedCheck ⟨2 ^ 24 * 11731, 2 ^ 24 * 13122⟩ (triplingDividedCofactorArm 11731 13122 3 5 1)
      0 (8, 1) (triplingDividedCofactorArm 11731 13122 1 0 1)
      [⟨5214, 3, 0, 1, true, 1, 3, true⟩,
       ⟨1305, 1, 0, 2, true, 3, 1, true⟩,
       ⟨1334880, 11, 0, 4, false, 1, 11, true⟩,
       ⟨166861, 8, 0, 0, true, 11, 8, true⟩] = true := by decide

private theorem clock37D19Checked :
    earlySignedCheck ⟨2 ^ 14 * 2983, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 2983 4374 81 10 1)
      0 (7, 1) (triplingDividedCofactorArm 2983 4374 1 0 1)
      [⟨63640, 7, 0, 0, false, 1, 7, false⟩] = true := by decide

private theorem clock37CommonChecked :
    earlySignedCheck ⟨2 ^ 19 * 51097, 2 ^ 19 * 118098⟩ (triplingDividedCofactorArm 51097 118098 1 176 243)
      0 (10, 1) (triplingDividedCofactorArm 51097 118098 1 0 1)
      [⟨7570, 3, 1, 0, true, 1, 3, true⟩,
       ⟨161506, 9, 0, 0, false, 3, 9, false⟩,
       ⟨136270, 4, 3, 0, false, 9, 4, false⟩,
       ⟨1292040, 12, 0, 2, true, 4, 12, false⟩,
       ⟨323028, 10, 0, 4, true, 12, 10, true⟩] = true := by decide

private theorem clock37D22Checked :
    earlySignedCheck ⟨2 ^ 20 * 11731, 2 ^ 20 * 39366⟩ (triplingDividedCofactorArm 11731 39366 1 11 3)
      0 (12, 1) (triplingDividedCofactorArm 11731 39366 1 0 1)
      [⟨1738, 3, 0, 0, true, 1, 3, true⟩,
       ⟨890190, 12, 0, 4, true, 3, 12, true⟩] = true := by decide

private theorem clock37D23Checked :
    earlySignedCheck ⟨2 ^ 19 * 877783, 2 ^ 19 * 1062882⟩ (triplingDividedCofactorArm 877783 1062882 1 392 27)
      0 (14, 1) (triplingDividedCofactorArm 877783 1062882 1 176 243)
      [⟨616662, 10, 0, 2, true, 1, 10, true⟩,
       ⟨9867096, 14, 0, 4, true, 10, 14, true⟩] = true := by decide

private theorem clock37D25Checked :
    earlySignedCheck ⟨2 ^ 19 * 7255075, 2 ^ 19 * 9565938⟩ (triplingDividedCofactorArm 7255075 9565938 1 2849 729)
      0 (12, 1) (triplingDividedCofactorArm 7255075 9565938 1 176 243)
      [⟨4529358, 13, 0, 4, true, 1, 13, true⟩,
       ⟨2264787, 12, 0, 3, true, 13, 12, true⟩,
       ⟨283104, 9, 0, 2, true, 12, 9, true⟩,
       ⟨2265516, 12, 0, 3, false, 9, 12, true⟩] = true := by decide

private def clock37LowerOffset (D : ℕ) : ℕ :=
  if D = 14 then 2 else if D = 15 then 5 else if D = 19 then 10 else
    if D = 20 ∨ D = 21 then 176 else if D = 22 then 11 else
      if D = 23 ∨ D = 24 then 392 else if D = 25 then 2849 else 1

private def clock37LowerExcess (D : ℕ) : ℕ :=
  if 20 ≤ D then 0 else if D = 14 then 6 else if D = 13 then 5 else
    if D = 15 then 1 else if D = 16 ∨ D = 17 then 2 else if D = 18 then 3 else 4

private def clock37LowerDenominatorExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 5 else if D = 22 then 1 else if D = 23 ∨ D = 24 then 3 else if D = 25 then 6 else 0

def triplingClockThirtySevenShallowMiddlePrice (D : ℕ) : ℕ :=
  if D = 15 then 2 ^ 24 else if D = 22 then 2 ^ 20 else if 20 ≤ D then 2 ^ 19 else 2 ^ 14

private theorem clock37Reference : ∀ D : Fin 26, 11 ≤ D.val →
    clock37LowerDenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 37 (clock37LowerDenominatorExponent D.val)
        (clock37LowerExcess D.val) (clock37LowerOffset D.val) 1 := by decide

theorem triplingClockThirtySevenShallowMiddleLanding {D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 37 * v) :
    shortcutStep^[37] u = (clock37LowerOffset D + 3 ^ clock37LowerExcess D * v) /
      3 ^ clock37LowerDenominatorExponent D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (37 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock37Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock37Budget : ∀ D : Fin 26, 11 ≤ D.val →
    3 ^ D.val * triplingClockThirtySevenShallowMiddlePrice D.val ≤ 2 ^ (D.val - 3 + 37) := by decide

private theorem clock37Price {d D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 37 * v) :
    triplingClockThirtySevenShallowMiddlePrice D * v ≤ 2 ^ d * u := by
  have hcoeff := (clock37Budget ⟨D, by omega⟩ hmin).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 37 ≤ d + 37))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 37) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock37ShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (hres : v % 4374 = 2983)
    (h15res : D = 15 → v % 13122 = 11731) (h22res : D = 22 → v % 39366 = 11731)
    (hwide : 20 ≤ D → v % 118098 = 51097) (h23res : 23 ≤ D → v % 1062882 = 877783)
    (h25res : D = 25 → v % 9565938 = 7255075)
    (hprice : triplingClockThirtySevenShallowMiddlePrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((clock37LowerOffset D + 3 ^ clock37LowerExcess D * v) / 3 ^ clock37LowerDenominatorExponent D) := by
  by_cases h15 : D = 15
  · subst D
    have hraw : 2 ^ 24 * v ≤ b := by simpa only [triplingClockThirtySevenShallowMiddlePrice, ite_true] using hprice
    norm_num [clock37LowerOffset, clock37LowerExcess, clock37LowerDenominatorExponent]
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (3 * v) 5] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock37D15Checked (h15res rfl) hraw hbelow
  by_cases h22 : D = 22
  · subst D
    have hraw : 2 ^ 20 * v ≤ b := by
      simpa only [triplingClockThirtySevenShallowMiddlePrice, show (22 : ℕ) ≠ 15 by decide, ite_true, ite_false] using hprice
    norm_num [clock37LowerOffset, clock37LowerExcess, clock37LowerDenominatorExponent]
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 11] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock37D22Checked (h22res rfl) hraw hbelow
  by_cases hlate : 20 ≤ D
  · have hb : 2 ^ 19 * v ≤ b := by
      simpa only [triplingClockThirtySevenShallowMiddlePrice, ite_eq_right h15, ite_eq_right h22, ite_eq_left hlate] using hprice
    have hy : P v ↔ P ((176 + v) / 243) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 176] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock37CommonChecked (hwide hlate) hb hbelow
    have hmid (h : 23 ≤ D) : P v ↔ P ((392 + v) / 27) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 176, Nat.add_comm v 392] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock37D23Checked (h23res h) hb hbelow
    have hend (h : D = 25) : P v ↔ P ((2849 + v) / 729) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 176, Nat.add_comm v 2849] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock37D25Checked (h25res h) hb hbelow
    interval_cases D <;> norm_num [clock37LowerOffset, clock37LowerExcess, clock37LowerDenominatorExponent]
    all_goals first | exact hy | exact (h22 rfl).elim | exact hmid (by decide) | exact hend rfl
  have hb : 2 ^ 14 * v ≤ b := by
    simpa only [triplingClockThirtySevenShallowMiddlePrice, ite_eq_right h15, ite_eq_right h22, ite_eq_right hlate] using hprice
  have h1 : P v ↔ P (3 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock37PureOneChecked hres hb hbelow
  have h2 : P v ↔ P (9 * v) := h1.trans (by
    simpa only [add_zero, Nat.div_one] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock37OneTwoChecked hres hb hbelow)
  have h3 : P v ↔ P (27 * v) := h2.trans (by
    simpa only [add_zero, Nat.div_one] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock37TwoThreeChecked hres hb hbelow)
  have h4 : P v ↔ P (81 * v) := h3.trans (by
    simpa only [add_zero, Nat.div_one] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock37ThreeFourChecked hres hb hbelow)
  have hm : P v ↔ P (2 + 729 * v) := h4.trans (by
    simpa only [add_zero, Nat.div_one, Nat.add_comm (729 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock37FourMixedChecked hres hb hbelow)
  have h19 : P v ↔ P (10 + 81 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (81 * v) 10] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock37D19Checked hres hb hbelow
  have hP1 : P v ↔ P (1 + 9 * v) := h1.trans (by
    simpa using (clock37PureLanding hp (E := 2) (by decide) hv).symm)
  have hP2 : P v ↔ P (1 + 27 * v) := h2.trans (by
    simpa using (clock37PureLanding hp (E := 3) (by decide) hv).symm)
  have hP3 : P v ↔ P (1 + 81 * v) := h3.trans (by
    simpa using (clock37PureLanding hp (E := 4) (by decide) hv).symm)
  have hP4 : P v ↔ P (1 + 243 * v) := h4.trans (by
    simpa using (clock37PureLanding hp (E := 5) (by decide) hv).symm)
  have hDle : D ≤ 19 := by omega
  interval_cases D <;> norm_num [clock37LowerOffset, clock37LowerExcess, clock37LowerDenominatorExponent]
  all_goals first | exact hP1 | exact hP2 | exact hP3 | exact hP4 | exact hm | exact h19 | exact (h15 rfl).elim

theorem triplingAgreement_of_clockThirtySevenShallowMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 11 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 37 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 37 * v by positivity)) hshape
  have hres : v % 4374 = 2983 :=
    triplingUpperCofactorResidue (m := 7) (r := 2983) (by omega) (by decide) hshape hv (by decide)
  have h15res (h : D = 15) : v % 13122 = 11731 :=
    triplingUpperCofactorResidue (m := 8) (r := 11731) (by omega) (by decide) hshape hv (by decide)
  have h22res (h : D = 22) : v % 39366 = 11731 :=
    triplingUpperCofactorResidue (m := 9) (r := 11731) (by omega) (by decide) hshape hv (by decide)
  have hwide (h : 20 ≤ D) : v % 118098 = 51097 :=
    triplingUpperCofactorResidue (m := 10) (r := 51097) (by omega) (by decide) hshape hv (by decide)
  have h23res (h : 23 ≤ D) : v % 1062882 = 877783 :=
    triplingUpperCofactorResidue (m := 12) (r := 877783) (by omega) (by decide) hshape hv (by decide)
  have h25res (h : D = 25) : v % 9565938 = 7255075 :=
    triplingUpperCofactorResidue (m := 14) (r := 7255075) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock37MiddleLabel hp (shortcutFork_halvings d u)).trans
    (clock37MiddleLabel hp (triplingClockThirtySevenShallowMiddleLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 37) hphase hshape
  have hcmp := clock37ShallowComparison hp hW hDlo hDhi hv hres h15res h22res hwide h23res h25res
    (clock37Price hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingPositive_phaseNext_fromPairedRational
#print axioms triplingClockThirtySevenShallowMiddleLanding
#print axioms triplingAgreement_of_clockThirtySevenShallowMiddle

end CollatzConjecture
