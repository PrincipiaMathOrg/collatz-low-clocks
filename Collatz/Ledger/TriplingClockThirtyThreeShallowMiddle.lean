import Collatz.Ledger.TriplingClockThirtyFourShallowMiddle

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 650000

private theorem clock33MiddleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock33PureLanding {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {E v : ℕ} (hE : 1 ≤ E) (hv : Odd v) : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
  simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using
    triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)

/-- An ordinary halving entry and a signed rational entry have the same
upper arm after seven steps on the second helper. -/
theorem triplingPositive_of_dyadicRationalPair {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b d k v : ℕ}
    (hd : 27 * d + 20 = 2 ^ (7 + k) * v) (hdMod : d % 9 = 1)
    (hcPrice : W (2 ^ k * v) < W b) (hdPrice : W d < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (1 + 2 ^ k * v) := by
  let c := 2 ^ k * v
  have hpow : 2 ^ (7 + k) * v = 128 * c := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 7 = 128 by decide]
  rw [hpow] at hd
  have hcPos : 0 < c := by omega
  have hdPos : 0 < d := by omega
  have hcMod : c % 9 = 1 := by omega
  have hd' : (27 : ℤ) * (d : ℤ) + 20 = 128 * (c : ℤ) := by exact_mod_cast hd
  have hl : (3 : ℤ) ^ 3 * (d : ℤ) = -20 + 2 ^ (7 + 0 : ℕ) * (c : ℤ) := by
    norm_num
    omega
  have hu : (3 : ℤ) * ((9 * d - 1 : ℕ) : ℤ) = -23 + 2 ^ (7 + 0 : ℕ) * (c : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * d)]
    push_cast
    omega
  have hleft := triplingRationalReplay_scaled (m := 3) (k := 0) (g := 7) (E := 0)
    (A := 1) (a := -20) (by decide) hl (by decide) (by decide)
  simp only [pow_zero, one_mul] at hleft
  have hright := shortcutRational_lift_numerator (D := 3) (a := -23) (z := -3) (k := 7) (H := 0)
    (e := 3) (by decide) hu (by decide) (by decide)
  have hjoin : shortcutStep^[7] (9 * d - 1) = 9 * c - 1 := by
    have hcast : (↑(shortcutStep^[7] (9 * d - 1)) : ℤ) = ((9 * c - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]
      push_cast
      omega
    exact_mod_cast hcast
  exact (clock33MiddleLabel hp (shortcutFork_halvings k v)).symm.trans
    ((hbelow c hcPos hcMod hcPrice).trans ((clock33MiddleLabel hp hjoin).symm.trans
      ((hbelow d hdPos hdMod hdPrice).symm.trans (clock33MiddleLabel hp hleft))))

private def clock33D15D19Prefix : List EarlySignedStep :=
  [⟨39439, 7, 1, 0, true, 1, 7, false⟩,
   ⟨59158, 6, 2, 0, false, 7, 6, false⟩,
   ⟨841356, 13, 0, 2, true, 6, 13, false⟩]

private def clock33LatePrefix : List EarlySignedStep :=
  [⟨39439, 7, 0, 0, true, 1, 7, false⟩,
   ⟨2524131, 13, 0, 2, true, 7, 13, false⟩,
   ⟨19720, 6, 0, 0, true, 13, 6, false⟩,
   ⟨39447, 7, 0, 4, true, 6, 7, true⟩]

private def clock33LateCommonStep : EarlySignedStep := ⟨406809, 10, 0, 3, true, 1, 10, true⟩

private theorem clock33PlusOneChecked :
    earlySignedCheck ⟨2 ^ 14 * 1801, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 1801 4374 1 1 1)
      0 (6, 0) (triplingDividedCofactorArm 1801 4374 1 0 1)
      [⟨38421, 7, 0, 3, true, 0, 6, false⟩] = true := by decide

private theorem clock33PureTwoChecked :
    earlySignedCheck ⟨2 ^ 14 * 1801, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 1801 4374 9 0 1)
      0 (14, 1) (triplingDividedCofactorArm 1801 4374 1 0 1)
      [⟨115264, 7, 1, 0, false, 0, 6, false⟩,
       ⟨4917924, 14, 0, 2, true, 0, 7, false⟩] = true := by decide

private theorem clock33TwoOneChecked :
    earlySignedCheck ⟨2 ^ 14 * 1801, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 1801 4374 3 0 1)
      0 (7, 1) (triplingDividedCofactorArm 1801 4374 9 0 1)
      [⟨38422, 7, 0, 0, true, 1, 7, false⟩] = true := by decide

private theorem clock33TwoMixedChecked :
    earlySignedCheck ⟨2 ^ 14 * 1801, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 1801 4374 81 2 1)
      0 (8, 0) (triplingDividedCofactorArm 1801 4374 9 0 1)
      [⟨461062, 9, 1, 0, false, 1, 9, false⟩] = true := by decide

private theorem clock33D15Checked :
    earlySignedCheck ⟨2 ^ 14 * 49915, 2 ^ 14 * 354294⟩ (triplingDividedCofactorArm 49915 354294 1 17 9)
      0 (13, 1) (triplingDividedCofactorArm 49915 354294 1 0 1)
      clock33D15D19Prefix = true := by decide

private theorem clock33CommonChecked :
    earlySignedCheck ⟨2 ^ 15 * 49915, 2 ^ 15 * 118098⟩ (triplingDividedCofactorArm 49915 118098 1 386 2187)
      0 (6, 1) (triplingDividedCofactorArm 49915 118098 1 0 1)
      (clock33LatePrefix ++
        [⟨19764, 6, 0, 4, true, 7, 6, true⟩]) = true := by decide

private theorem clock33D22Checked :
    earlySignedCheck ⟨2 ^ 15 * 49915, 2 ^ 15 * 118098⟩ (triplingDividedCofactorArm 49915 118098 1 116 27)
      0 (7, 1) (triplingDividedCofactorArm 49915 118098 1 0 1)
      clock33LatePrefix = true := by decide

private theorem clock33D18Checked :
    earlySignedCheck ⟨2 ^ 14 * 1801, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 1801 4374 9 4 1)
      0 (9, 1) (triplingDividedCofactorArm 1801 4374 1 0 1)
      [⟨153714, 9, 0, 1, true, 1, 9, false⟩] = true := by decide

private theorem clock33D19Checked :
    earlySignedCheck ⟨2 ^ 14 * 49915, 2 ^ 14 * 354294⟩ (triplingDividedCofactorArm 49915 354294 9 17 1)
      0 (4, 1) (triplingDividedCofactorArm 49915 354294 1 0 1)
      (clock33D15D19Prefix ++
        [⟨1682784, 14, 0, 2, false, 13, 14, false⟩,
         ⟨133111, 4, 4, 0, true, 14, 4, false⟩]) = true := by decide

private theorem clock33D23Checked :
    earlySignedCheck ⟨2 ^ 15 * 15638851, 2 ^ 15 * 28697814⟩ (triplingDividedCofactorArm 15638851 28697814 1 5489 729)
      0 (10, 1) (triplingDividedCofactorArm 15638851 28697814 1 386 2187)
      ([clock33LateCommonStep] ++
        [⟨1627398, 12, 0, 3, true, 10, 12, true⟩,
         ⟨406863, 10, 0, 4, true, 12, 10, true⟩]) = true := by decide

private theorem clock33D25Checked :
    earlySignedCheck ⟨2 ^ 15 * 15638851, 2 ^ 15 * 28697814⟩ (triplingDividedCofactorArm 15638851 28697814 1 28817 19683)
      0 (12, 1) (triplingDividedCofactorArm 15638851 28697814 1 386 2187)
      ([clock33LateCommonStep] ++
        [⟨203418, 9, 0, 3, true, 10, 9, true⟩,
         ⟨6511698, 14, 0, 3, true, 9, 14, true⟩,
         ⟨1627938, 12, 0, 4, true, 14, 12, true⟩]) = true := by decide

private def clock33LowerOffset (D : ℕ) : ℕ :=
  if D = 14 then 2 else if D = 15 then 17 else if D = 18 then 4 else if D = 19 then 17 else
    if D = 20 ∨ D = 21 then 386 else if D = 22 then 116 else
      if D = 23 ∨ D = 24 then 5489 else if D = 25 then 28817 else 1

private def clock33LowerExcess (D : ℕ) : ℕ :=
  if D = 15 ∨ D = 16 ∨ D = 17 ∨ 20 ≤ D then 0 else if D = 14 then 4 else
    if D = 13 then 3 else 2

private def clock33LowerDenominatorExponent (D : ℕ) : ℕ :=
  if D = 15 then 2 else if D = 20 ∨ D = 21 then 7 else if D = 22 then 3 else
    if D = 23 ∨ D = 24 then 6 else if D = 25 then 9 else 0

def triplingClockThirtyThreeShallowMiddlePrice (D : ℕ) : ℕ :=
  if 20 ≤ D then 2 ^ 15 else 2 ^ 14

private theorem clock33Reference : ∀ D : Fin 26, 11 ≤ D.val →
    clock33LowerDenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 33 (clock33LowerDenominatorExponent D.val)
        (clock33LowerExcess D.val) (clock33LowerOffset D.val) 1 := by decide

theorem triplingClockThirtyThreeShallowMiddleLanding {D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 33 * v) :
    shortcutStep^[33] u = (clock33LowerOffset D + 3 ^ clock33LowerExcess D * v) /
      3 ^ clock33LowerDenominatorExponent D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (33 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock33Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock33Budget : ∀ D : Fin 26, 11 ≤ D.val →
    3 ^ D.val * triplingClockThirtyThreeShallowMiddlePrice D.val ≤ 2 ^ (D.val - 3 + 33) := by decide

private theorem clock33Price {d D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 33 * v) :
    triplingClockThirtyThreeShallowMiddlePrice D * v ≤ 2 ^ d * u := by
  have hcoeff := (clock33Budget ⟨D, by omega⟩ hmin).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 33 ≤ d + 33))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 33) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock33ShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (hwide : v % 354294 = 49915)
    (h23res : 23 ≤ D → v % 28697814 = 15638851) (hprice : triplingClockThirtyThreeShallowMiddlePrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((clock33LowerOffset D + 3 ^ clock33LowerExcess D * v) / 3 ^ clock33LowerDenominatorExponent D) := by
  have h10 : v % 118098 = 49915 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 118098 ∣ 354294), hwide]
  by_cases hlate : 20 ≤ D
  · have hb : 2 ^ 15 * v ≤ b := by simpa only [triplingClockThirtyThreeShallowMiddlePrice, ite_eq_left hlate] using hprice
    have hy : P v ↔ P ((386 + v) / 2187) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 386] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock33CommonChecked h10 hb hbelow
    have h22 : P v ↔ P ((116 + v) / 27) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 116] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock33D22Checked h10 hb hbelow
    have hmid (h : 23 ≤ D) : P v ↔ P ((5489 + v) / 729) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 386, Nat.add_comm v 5489] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock33D23Checked (h23res h) hb hbelow
    have hend (h : 23 ≤ D) : P v ↔ P ((28817 + v) / 19683) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 386, Nat.add_comm v 28817] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock33D25Checked (h23res h) hb hbelow
    interval_cases D <;> norm_num [clock33LowerOffset, clock33LowerExcess, clock33LowerDenominatorExponent]
    all_goals first | exact hy | exact h22 | exact hmid (by decide) | exact hend (by decide)
  have hb : 2 ^ 14 * v ≤ b := by
    simpa only [triplingClockThirtyThreeShallowMiddlePrice, ite_eq_right hlate] using hprice
  have hres : v % 4374 = 1801 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 4374 ∣ 354294), hwide]
  have h15 : P v ↔ P ((17 + v) / 9) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 17] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock33D15Checked hwide hb hbelow
  have h0 : P v ↔ P (1 + v) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 1] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock33PlusOneChecked hres hb hbelow
  have h2 : P v ↔ P (9 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock33PureTwoChecked hres hb hbelow
  have h1 : P v ↔ P (3 * v) := h2.trans (by
    simpa only [add_zero, Nat.div_one] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock33TwoOneChecked hres hb hbelow)
  have hm : P v ↔ P (2 + 81 * v) := h2.trans (by
    simpa only [add_zero, Nat.div_one, Nat.add_comm (81 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock33TwoMixedChecked hres hb hbelow)
  have hP1 : P v ↔ P (1 + 9 * v) := h1.trans (by
    simpa using (clock33PureLanding hp (E := 2) (by decide) hv).symm)
  have hP2 : P v ↔ P (1 + 27 * v) := h2.trans (by
    simpa using (clock33PureLanding hp (E := 3) (by decide) hv).symm)
  have h18 : P v ↔ P (4 + 9 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (9 * v) 4] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock33D18Checked hres hb hbelow
  have h19 : P v ↔ P (17 + 9 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (9 * v) 17] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock33D19Checked hwide hb hbelow
  have hDle : D ≤ 19 := by omega
  interval_cases D <;> norm_num [clock33LowerOffset, clock33LowerExcess, clock33LowerDenominatorExponent]
  all_goals first | exact h0 | exact hP1 | exact hP2 | exact hm | exact h15 | exact h18 | exact h19

theorem triplingAgreement_of_clockThirtyThreeShallowMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 11 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 33 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 33 * v by positivity)) hshape
  have hwide : v % 354294 = 49915 :=
    triplingUpperCofactorResidue (m := 11) (r := 49915) hDlo (by decide) hshape hv (by decide)
  have h23res (h : 23 ≤ D) : v % 28697814 = 15638851 :=
    triplingUpperCofactorResidue (m := 15) (r := 15638851) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock33MiddleLabel hp (shortcutFork_halvings d u)).trans
    (clock33MiddleLabel hp (triplingClockThirtyThreeShallowMiddleLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 33) hphase hshape
  have hcmp := clock33ShallowComparison hp hW hDlo hDhi hv hwide h23res
    (clock33Price hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingPositive_of_dyadicRationalPair
#print axioms triplingClockThirtyThreeShallowMiddleLanding
#print axioms triplingAgreement_of_clockThirtyThreeShallowMiddle

end CollatzConjecture
