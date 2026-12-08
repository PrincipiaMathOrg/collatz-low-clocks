import Collatz.Ledger.TriplingClockThirtyFiveShallowMiddle

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 650000

private theorem clock34MiddleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A paid signed rational helper reaches an arbitrary negative phase
when its lower reference has reached zero and its upper reference minus one. -/
theorem triplingNegativePhase_of_signedRationalHelper {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b c v a m t k E : ℕ}
    (hc : 3 ^ (m + 2) * c + a = 2 ^ (t + k) * v)
    (hl : TriplingScaledClockReplay (m + 2) t 0 0 0 (-(a : ℤ)))
    (hu : (shortcutRationalNumeratorStep ((3 : ℤ) ^ m))^[t] (-(a : ℤ) - 3 ^ m) = -(3 ^ m : ℤ))
    (hou : shortcutRationalOddCount ((3 : ℤ) ^ m) t (-(a : ℤ) - 3 ^ m) = m + E)
    (hcMod : c % 9 = 1) (hprice : W c < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ (E + k) * v - 1) := by
  let z := 2 ^ k * v
  have hcPos : 0 < c := by omega
  have hv : 0 < v := by
    apply Nat.pos_of_ne_zero
    intro hv0
    rw [hv0, mul_zero] at hc
    have hpos : 0 < 3 ^ (m + 2) * c := by positivity
    omega
  have hzPos : 0 < z := by dsimp [z]; positivity
  have hpow : 2 ^ (t + k) * v = 2 ^ t * z := by rw [pow_add, mul_assoc]
  rw [hpow] at hc
  have hcz : (3 : ℤ) ^ (m + 2) * (c : ℤ) + (a : ℤ) = 2 ^ (t + 0) * (z : ℤ) := by
    exact_mod_cast hc
  have hLShape : (3 : ℤ) ^ (m + 2) * (c : ℤ) = -(a : ℤ) + 2 ^ (t + 0) * (z : ℤ) := by
    linarith [hcz]
  have hfac : (3 : ℤ) ^ m * 9 = 3 ^ (m + 2) := by
    rw [pow_add, show (3 : ℤ) ^ 2 = 9 by decide]
  have hUShape : (3 : ℤ) ^ m * ((9 * c - 1 : ℕ) : ℤ) =
      -(a : ℤ) - 3 ^ m + 2 ^ (t + 0) * (z : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]
    push_cast
    rw [mul_sub, ← mul_assoc, hfac, mul_one]
    linarith [hcz]
  have hL := triplingRationalReplay_scaled (by omega : 0 ≤ m + 2) hLShape hl.1 hl.2
  have hOdd : (3 : ℤ) ^ m % 2 = 1 := Int.odd_iff.mp ((by decide : Odd (3 : ℤ)).pow)
  have hU := shortcutRational_lift_numerator (H := 0) hOdd hUShape hu hou
  simp only [pow_zero, one_mul, zero_add] at hL
  have hRcast : (↑(shortcutStep^[t] (9 * c - 1)) : ℤ) = 3 ^ E * (z : ℤ) - 1 := by
    apply mul_left_cancel₀ (by positivity : (3 : ℤ) ^ m ≠ 0)
    rw [hU, pow_zero, one_mul, pow_add]
    ring
  have hR : shortcutStep^[t] (9 * c - 1) = 3 ^ E * z - 1 := by
    have hcast : (↑(shortcutStep^[t] (9 * c - 1)) : ℤ) = ((3 ^ E * z - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt (Nat.mul_pos (by positivity) hzPos))]
      push_cast
      exact hRcast
    exact_mod_cast hcast
  have hfinish : P (3 ^ E * z - 1) ↔ P (3 ^ (E + k) * v - 1) := by
    rw [show 3 ^ E * z = 2 ^ k * (3 ^ E * v) by dsimp [z]; ring,
      show 3 ^ (E + k) * v = 3 ^ k * (3 ^ E * v) by rw [pow_add]; ring]
    exact clock34MiddleLabel hp (adaptive_odd_shift k (3 ^ E * v) (by positivity))
  exact (clock34MiddleLabel hp (shortcutFork_halvings k v)).symm.trans
    ((clock34MiddleLabel hp hL).symm.trans ((hbelow c hcPos hcMod hprice).trans
      ((clock34MiddleLabel hp hR).trans hfinish)))

/-- The minus 58/27 and minus 61/3 references yield a light entry with
nine fixed steps and any additional binary precision. -/
theorem triplingNegativePhase_of_minusFiftyEight {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v k : ℕ} (hr : (2 ^ (9 + k) * v) % 6561 = 3973) (hprice : 2 ^ (9 + k) * v ≤ 27 * b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ (2 + k) * v - 1) := by
  let c := (2 ^ (9 + k) * v - 58) / 27
  have hc : 27 * c + 58 = 2 ^ (9 + k) * v := by dsimp [c]; omega
  have hpow : 2 ^ (9 + k) * v = 512 * (2 ^ k * v) := by
    rw [pow_add, mul_assoc, show (2 : ℕ) ^ 9 = 512 by decide]
  have h16 : c % 16 = 2 := by
    have hh := hc
    rw [hpow] at hh
    omega
  have h243 : c % 243 = 145 := by omega
  have hcMod : c % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 243), h243]
  have hEven : c % 2 = 0 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have hcheap : W c < W b := by
    rw [triplingEvenHelper_weight_of_residues hW hEven (by omega) (by omega)
      (by rw [h243]; decide) (by rw [h243]; decide)]
    exact (show c < b by omega).trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _))
  exact triplingNegativePhase_of_signedRationalHelper hp (m := 1) (a := 58) (t := 9) (E := 2) (k := k)
    hc (by decide) (by decide) (by decide) hcMod hcheap hbelow

private def clock34TwoLightSteps : List EarlySignedStep :=
  [⟨2152882, 10, 2, 0, false, 1, 10, false⟩,
   ⟨3827340, 14, 0, 2, true, 10, 14, false⟩]

private def clock34LatePrefix : List EarlySignedStep :=
  clock34TwoLightSteps ++
    [⟨119583, 9, 0, 3, true, 14, 9, true⟩,
     ⟨239193, 10, 0, 4, true, 9, 10, true⟩]

private theorem clock34MixedMinusOneChecked :
    earlySignedCheck ⟨2 ^ 14 * 4181, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 4181 4374 3 2 1)
      0 (7, 0) (triplingDividedCofactorArm 4181 4374 1 0 1)
      [⟨178389, 8, 0, 3, true, 0, 7, false⟩] = true := by decide

private theorem clock34MinusOneZeroChecked :
    earlySignedCheck ⟨2 ^ 14 * 4181, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 4181 4374 9 2 1)
      0 (10, 0) (triplingDividedCofactorArm 4181 4374 3 2 1)
      [⟨1427166, 11, 0, 3, false, 0, 10, false⟩,
       ⟨11417347, 14, 0, 0, true, 10, 13, false⟩,
       ⟨1204174, 6, 3, 0, true, 13, 5, false⟩,
       ⟨1427169, 11, 0, 1, true, 5, 10, false⟩] = true := by decide

private theorem clock34ZeroOneChecked :
    earlySignedCheck ⟨2 ^ 14 * 4181, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 4181 4374 27 2 1)
      0 (10, 0) (triplingDividedCofactorArm 4181 4374 9 2 1)
      [⟨11417202, 14, 0, 2, false, 0, 13, false⟩,
       ⟨1427140, 11, 0, 0, false, 13, 10, false⟩] = true := by decide

private theorem clock34OneTwoChecked :
    earlySignedCheck ⟨2 ^ 14 * 4181, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 4181 4374 81 2 1)
      0 (7, 0) (triplingDividedCofactorArm 4181 4374 27 2 1)
      [⟨178390, 8, 0, 0, false, 0, 7, false⟩] = true := by decide

private theorem clock34TwoThreeChecked :
    earlySignedCheck ⟨2 ^ 14 * 4181, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 4181 4374 27 0 1)
      0 (10, 1) (triplingDividedCofactorArm 4181 4374 81 2 1)
      [⟨2140678, 10, 1, 0, false, 0, 9, false⟩] = true := by decide

private theorem clock34D15Checked :
    earlySignedCheck ⟨2 ^ 14 * 113531, 2 ^ 14 * 354294⟩ (triplingDividedCofactorArm 113531 354294 1 10 3)
      0 (13, 1) (triplingDividedCofactorArm 113531 354294 1 0 1)
      (clock34TwoLightSteps ++
        [⟨717706, 10, 1, 0, false, 14, 10, false⟩,
         ⟨1913860, 13, 0, 0, false, 10, 13, false⟩]) = true := by decide

private theorem clock34CommonChecked :
    earlySignedCheck ⟨2 ^ 16 * 113531, 2 ^ 16 * 354294⟩ (triplingDividedCofactorArm 113531 354294 1 193 2187)
      0 (7, 1) (triplingDividedCofactorArm 113531 354294 1 0 1)
      (clock34LatePrefix ++ [⟨29916, 7, 0, 3, true, 10, 7, true⟩]) = true := by decide

private theorem clock34D22Checked :
    earlySignedCheck ⟨2 ^ 16 * 113531, 2 ^ 16 * 354294⟩ (triplingDividedCofactorArm 113531 354294 1 58 27)
      0 (10, 1) (triplingDividedCofactorArm 113531 354294 1 0 1)
      clock34LatePrefix = true := by decide

private theorem clock34D19Checked :
    earlySignedCheck ⟨2 ^ 14 * 113531, 2 ^ 14 * 118098⟩ (triplingDividedCofactorArm 113531 118098 27 26 1)
      0 (11, 1) (triplingDividedCofactorArm 113531 118098 1 0 1)
      [⟨2152882, 10, 1, 0, false, 1, 10, false⟩,
       ⟨22963995, 15, 0, 2, false, 10, 15, false⟩,
       ⟨1435267, 11, 0, 0, false, 15, 11, false⟩] = true := by decide

private theorem clock34D23Checked :
    earlySignedCheck ⟨2 ^ 16 * 5427941, 2 ^ 16 * 9565938⟩ (triplingDividedCofactorArm 5427941 9565938 1 2866 243)
      0 (9, 1) (triplingDividedCofactorArm 5427941 9565938 1 193 2187)
      [⟨847179, 11, 0, 4, true, 1, 11, true⟩,
       ⟨423630, 10, 0, 4, true, 11, 10, true⟩,
       ⟨26488, 6, 0, 0, false, 10, 6, true⟩,
       ⟨211899, 9, 0, 1, false, 6, 9, true⟩] = true := by decide

private theorem clock34D25Checked :
    earlySignedCheck ⟨2 ^ 16 * 43691693, 2 ^ 16 * 86093442⟩ (triplingDividedCofactorArm 43691693 86093442 1 17689 6561)
      0 (4, 1) (triplingDividedCofactorArm 43691693 86093442 1 193 2187)
      [⟨11836, 5, 0, 0, false, 1, 5, true⟩,
       ⟨3029994, 13, 0, 3, true, 5, 13, true⟩,
       ⟨757512, 11, 0, 4, true, 13, 11, true⟩,
       ⟨5922, 4, 0, 2, false, 11, 4, true⟩] = true := by decide

private def clock34LowerOffset (D : ℕ) : ℕ :=
  if D = 14 then 1 else if D = 15 then 10 else if D = 19 then 26 else
    if D = 20 ∨ D = 21 then 193 else if D = 22 then 58 else
      if D = 23 ∨ D = 24 then 2866 else if D = 25 then 17689 else 2

private def clock34LowerExcess (D : ℕ) : ℕ :=
  if D = 15 ∨ 20 ≤ D then 0 else if D = 13 ∨ D = 14 then 4 else
    if D = 16 ∨ D = 17 then 1 else if D = 18 then 2 else 3

private def clock34LowerDenominatorExponent (D : ℕ) : ℕ :=
  if D = 15 then 1 else if D = 20 ∨ D = 21 then 7 else if D = 22 then 3 else
    if D = 23 ∨ D = 24 then 5 else if D = 25 then 8 else 0

def triplingClockThirtyFourShallowMiddlePrice (D : ℕ) : ℕ :=
  if 20 ≤ D then 2 ^ 16 else 2 ^ 14

private theorem clock34Reference : ∀ D : Fin 26, 11 ≤ D.val →
    clock34LowerDenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 34 (clock34LowerDenominatorExponent D.val)
        (clock34LowerExcess D.val) (clock34LowerOffset D.val) 1 := by decide

theorem triplingClockThirtyFourShallowMiddleLanding {D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 34 * v) :
    shortcutStep^[34] u = (clock34LowerOffset D + 3 ^ clock34LowerExcess D * v) /
      3 ^ clock34LowerDenominatorExponent D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (34 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock34Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock34Budget : ∀ D : Fin 26, 11 ≤ D.val →
    3 ^ D.val * triplingClockThirtyFourShallowMiddlePrice D.val ≤ 2 ^ (D.val - 3 + 34) := by decide

private theorem clock34Price {d D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 34 * v) :
    triplingClockThirtyFourShallowMiddlePrice D * v ≤ 2 ^ d * u := by
  have hcoeff := (clock34Budget ⟨D, by omega⟩ hmin).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 34 ≤ d + 34))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 34) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock34ShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (hwide : v % 354294 = 113531)
    (h23res : 23 ≤ D → v % 9565938 = 5427941) (h25res : D = 25 → v % 86093442 = 43691693)
    (hprice : triplingClockThirtyFourShallowMiddlePrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((clock34LowerOffset D + 3 ^ clock34LowerExcess D * v) / 3 ^ clock34LowerDenominatorExponent D) := by
  by_cases hlate : 20 ≤ D
  · have hb : 2 ^ 16 * v ≤ b := by simpa only [triplingClockThirtyFourShallowMiddlePrice, ite_eq_left hlate] using hprice
    have hy : P v ↔ P ((193 + v) / 2187) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 193] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock34CommonChecked hwide hb hbelow
    have h22 : P v ↔ P ((58 + v) / 27) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 58] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock34D22Checked hwide hb hbelow
    have hmid (h : 23 ≤ D) : P v ↔ P ((2866 + v) / 243) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 193, Nat.add_comm v 2866] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock34D23Checked (h23res h) hb hbelow
    have hend (h : D = 25) : P v ↔ P ((17689 + v) / 6561) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 193, Nat.add_comm v 17689] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock34D25Checked (h25res h) hb hbelow
    interval_cases D <;> norm_num [clock34LowerOffset, clock34LowerExcess, clock34LowerDenominatorExponent]
    all_goals first | exact hy | exact h22 | exact hmid (by decide) | exact hend rfl
  have hb : 2 ^ 14 * v ≤ b := by
    simpa only [triplingClockThirtyFourShallowMiddlePrice, ite_eq_right hlate] using hprice
  have hres : v % 4374 = 4181 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 4374 ∣ 354294), hwide]
  have h10 : v % 118098 = 113531 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 118098 ∣ 354294), hwide]
  have h15 : P v ↔ P ((10 + v) / 3) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 10] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock34D15Checked hwide hb hbelow
  have hm : P v ↔ P (2 + 3 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (3 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock34MixedMinusOneChecked hres hb hbelow
  have h0 : P v ↔ P (2 + 9 * v) := hm.trans (by
    simpa only [Nat.div_one, Nat.add_comm (3 * v) 2, Nat.add_comm (9 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock34MinusOneZeroChecked hres hb hbelow)
  have h1 : P v ↔ P (2 + 27 * v) := h0.trans (by
    simpa only [Nat.div_one, Nat.add_comm (9 * v) 2, Nat.add_comm (27 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock34ZeroOneChecked hres hb hbelow)
  have h2 : P v ↔ P (2 + 81 * v) := h1.trans (by
    simpa only [Nat.div_one, Nat.add_comm (27 * v) 2, Nat.add_comm (81 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock34OneTwoChecked hres hb hbelow)
  have h3 : P v ↔ P (27 * v) := h2.trans (by
    simpa only [add_zero, Nat.div_one, Nat.add_comm (81 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock34TwoThreeChecked hres hb hbelow)
  have h14 : P v ↔ P (1 + 81 * v) := h3.trans (by
    simpa [triplingMixedPhaseLabel] using
      (triplingRationalBridgePhase hp (X := v) (n := 0) (E := 4) (i := 3) hv (by decide)).symm)
  have h19 : P v ↔ P (26 + 27 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (27 * v) 26] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock34D19Checked h10 hb hbelow
  have hDle : D ≤ 19 := by omega
  interval_cases D <;> norm_num [clock34LowerOffset, clock34LowerExcess, clock34LowerDenominatorExponent]
  all_goals first | exact hm | exact h0 | exact h1 | exact h2 | exact h14 | exact h15 | exact h19

theorem triplingAgreement_of_clockThirtyFourShallowMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 11 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 34 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 34 * v by positivity)) hshape
  have hwide : v % 354294 = 113531 :=
    triplingUpperCofactorResidue (m := 11) (r := 113531) hDlo (by decide) hshape hv (by decide)
  have h23res (h : 23 ≤ D) : v % 9565938 = 5427941 :=
    triplingUpperCofactorResidue (m := 14) (r := 5427941) (by omega) (by decide) hshape hv (by decide)
  have h25res (h : D = 25) : v % 86093442 = 43691693 :=
    triplingUpperCofactorResidue (m := 16) (r := 43691693) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock34MiddleLabel hp (shortcutFork_halvings d u)).trans
    (clock34MiddleLabel hp (triplingClockThirtyFourShallowMiddleLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 34) hphase hshape
  have hcmp := clock34ShallowComparison hp hW hDlo hDhi hv hwide h23res h25res
    (clock34Price hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingNegativePhase_of_signedRationalHelper
#print axioms triplingNegativePhase_of_minusFiftyEight
#print axioms triplingClockThirtyFourShallowMiddleLanding
#print axioms triplingAgreement_of_clockThirtyFourShallowMiddle

end CollatzConjecture
