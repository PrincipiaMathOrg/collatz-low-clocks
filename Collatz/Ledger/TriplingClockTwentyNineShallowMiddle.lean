import Collatz.Ledger.TriplingClockThirtyShallowMiddle

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 650000

private theorem clock29MiddleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A shorter signed reference that reaches zero frees the upper replay
clock. The lower clock and its affine endpoint can vary independently. -/
theorem triplingAgreement_of_upperZeroRationalReference {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b c v m H t k E A : ℕ} {a : ℤ}
    (ht : t ≤ H) (hk : k ≤ m + 2)
    (hc : (3 : ℤ) ^ (m + 2) * (c : ℤ) = a + 2 ^ (H + 0) * (v : ℤ))
    (hL : TriplingScaledClockReplay (m + 2) H k E A a)
    (hU : TriplingScaledClockReplay m t 0 0 0 (a - 3 ^ m))
    (hcPos : 0 < c) (hcMod : c % 9 = 1) (hprice : W c < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((A + 3 ^ E * v) / 3 ^ k) := by
  let z := 2 ^ (H - t) * v
  have hz : (2 : ℤ) ^ (H + 0) * (v : ℤ) = 2 ^ (t + 0) * (z : ℤ) := by
    calc
      _ = (2 : ℤ) ^ (t + (H - t)) * (v : ℤ) := by
        rw [Nat.add_zero, show t + (H - t) = H by omega]
      _ = _ := by dsimp [z]; push_cast; rw [pow_add, mul_assoc]
  have hr : (3 : ℤ) ^ m * ((9 * c - 1 : ℕ) : ℤ) = (a - 3 ^ m) + 2 ^ (t + 0) * (z : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]
    push_cast
    calc
      _ = (3 : ℤ) ^ (m + 2) * (c : ℤ) - 3 ^ m := by rw [pow_add]; norm_num; ring
      _ = _ := by rw [hc, hz]; ring
  have hl := triplingRationalReplay_scaled hk hc hL.1 hL.2
  have hleft : shortcutStep^[H] c = (A + 3 ^ E * v) / 3 ^ k := by
    rw [← hl, Nat.mul_div_cancel_left _ (by positivity)]
  have hright := triplingRationalReplay_scaled (by omega : 0 ≤ m) hr hU.1 hU.2
  simp only [pow_zero, one_mul, zero_add] at hright
  have hu := (clock29MiddleLabel hp hright).trans (clock29MiddleLabel hp (shortcutFork_halvings (H - t) v))
  exact hu.symm.trans ((hbelow c hcPos hcMod hprice).symm.trans (clock29MiddleLabel hp hleft))

/-- The signed helper at reference -47/243 has an upper zero return
at step six and a lower landing at one at step nine. -/
theorem triplingAgreement_of_minusFortySevenAtNine {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b c v : ℕ} (hc : 243 * c + 47 = 512 * v)
    (hcMod : c % 9 = 1) (hprice : W c < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (1 + v) := by
  have hc' : (243 : ℤ) * (c : ℤ) + 47 = 512 * (v : ℤ) := by exact_mod_cast hc
  have hshape : (3 : ℤ) ^ (3 + 2 : ℕ) * (c : ℤ) = -47 + 2 ^ (9 + 0 : ℕ) * (v : ℤ) := by
    norm_num
    omega
  simpa only [pow_zero, one_mul, Nat.div_one] using
    triplingAgreement_of_upperZeroRationalReference hp (t := 6) (k := 0) (E := 0) (A := 1)
      (by decide) (by decide) hshape (by decide) (by decide) (by omega) hcMod hprice hbelow

private theorem clock29PlusOneChecked :
    earlySignedCheck ⟨2 ^ 14 * 31003, 2 ^ 14 * 39366⟩ (triplingDividedCofactorArm 31003 39366 1 1 1)
      0 (9, 0) (triplingDividedCofactorArm 31003 39366 1 0 1)
      [⟨587907, 10, 0, 2, true, 0, 9, false⟩] = true := by decide

private theorem clock29MixedZeroChecked :
    earlySignedCheck ⟨2 ^ 14 * 385, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 385 4374 9 2 1)
      0 (11, 0) (triplingDividedCofactorArm 385 4374 1 0 1)
      [⟨262953, 12, 0, 3, false, 1, 12, false⟩] = true := by decide

private theorem clock29D15Checked :
    earlySignedCheck ⟨2 ^ 14 * 31003, 2 ^ 14 * 118098⟩ (triplingDividedCofactorArm 31003 118098 1 101 243)
      0 (0, 1) (triplingDividedCofactorArm 31003 118098 1 0 1)
      [⟨195969, 10, 0, 1, true, 1, 10, false⟩,
       ⟨97986, 9, 0, 1, true, 10, 9, false⟩,
       ⟨3135942, 14, 0, 3, true, 9, 14, false⟩,
       ⟨98019, 9, 0, 2, true, 14, 9, false⟩,
       ⟨766, 2, 0, 0, true, 9, 2, false⟩,
       ⟨192, 0, 0, 1, true, 2, 0, true⟩] = true := by decide

private theorem clock29D16Checked :
    earlySignedCheck ⟨2 ^ 14 * 4759, 2 ^ 14 * 13122⟩ (triplingDividedCofactorArm 4759 13122 1 2 9)
      0 (9, 1) (triplingDividedCofactorArm 4759 13122 1 0 1)
      [⟨1082979, 12, 0, 2, false, 1, 12, false⟩,
       ⟨114220, 4, 3, 0, false, 12, 4, false⟩,
       ⟨1082973, 12, 0, 1, true, 4, 12, false⟩,
       ⟨541488, 11, 0, 1, true, 12, 11, false⟩,
       ⟨135378, 9, 0, 3, true, 11, 9, false⟩] = true := by decide

private theorem clock29Shift27Checked :
    earlySignedCheck ⟨2 ^ 5 * 63685825, 2 ^ 5 * 86093442⟩ (triplingDividedCofactorArm 63685825 86093442 1 0 1)
      0 (17, 1) (triplingDividedCofactorArm 63685825 86093442 1 27 1)
      [⟨17670556, 15, 0, 0, false, 1, 15, false⟩,
       ⟨238552498, 14, 3, 0, false, 15, 14, false⟩,
       ⟨1908419860, 17, 3, 0, false, 14, 17, false⟩] = true := by decide

private theorem clock29CommonChecked :
    earlySignedCheck ⟨2 ^ 11 * 3101551, 2 ^ 11 * 3188646⟩ (triplingDividedCofactorArm 3101551 3188646 1 6176 2187)
      0 (8, 1) (triplingDividedCofactorArm 3101551 3188646 1 0 1)
      [⟨6534955, 10, 2, 0, true, 1, 10, false⟩,
       ⟨3267478, 9, 2, 0, true, 10, 9, false⟩,
       ⟨2904426, 12, 0, 2, true, 9, 12, false⟩,
       ⟨5673, 3, 0, 1, true, 12, 3, true⟩,
       ⟨11349, 4, 0, 2, true, 3, 4, true⟩,
       ⟨2838, 2, 0, 1, false, 4, 2, true⟩,
       ⟨181602, 8, 0, 4, true, 2, 8, true⟩] = true := by decide

private def clock29LateSharedSteps : List EarlySignedStep :=
  [⟨181602, 8, 0, 4, false, 1, 8, true⟩,
   ⟨2838, 2, 0, 1, true, 8, 2, true⟩]

private theorem clock29D21Checked :
    earlySignedCheck ⟨2 ^ 11 * 3101551, 2 ^ 11 * 3188646⟩ (triplingDividedCofactorArm 3101551 3188646 1 1802 6561)
      0 (2, 1) (triplingDividedCofactorArm 3101551 3188646 1 6176 2187)
      clock29LateSharedSteps = true := by decide

private theorem clock29D22Checked :
    earlySignedCheck ⟨2 ^ 11 * 3101551, 2 ^ 11 * 3188646⟩ (triplingDividedCofactorArm 3101551 3188646 1 1073 729)
      0 (4, 1) (triplingDividedCofactorArm 3101551 3188646 1 6176 2187)
      (clock29LateSharedSteps ++ [⟨11349, 4, 0, 2, false, 2, 4, true⟩]) = true := by decide

private theorem clock29D23Checked :
    earlySignedCheck ⟨2 ^ 11 * 63685825, 2 ^ 11 * 86093442⟩ (triplingDividedCofactorArm 63685825 86093442 1 80534 6561)
      0 (11, 1) (triplingDividedCofactorArm 63685825 86093442 1 6176 2187)
      [⟨34515, 6, 0, 2, true, 1, 6, true⟩,
       ⟨17262, 5, 0, 2, true, 6, 5, true⟩,
       ⟨4421556, 13, 0, 2, false, 5, 13, false⟩,
       ⟨1105245, 11, 0, 4, true, 13, 11, true⟩] = true := by decide

private theorem clock29D25Checked :
    earlySignedCheck ⟨2 ^ 11 * 752433361, 2 ^ 11 * 774840978⟩ (triplingDividedCofactorArm 752433361 774840978 1 264242 177147)
      0 (14, 1) (triplingDividedCofactorArm 752433361 774840978 1 6176 2187)
      [⟨5799276, 13, 0, 4, true, 1, 13, true⟩,
       ⟨45309, 6, 0, 1, false, 13, 6, true⟩,
       ⟨1223353, 6, 3, 0, true, 6, 6, true⟩,
       ⟨11599200, 14, 0, 4, true, 6, 14, true⟩] = true := by decide

/-- Three light comparisons translate by 27 along the exact odd ternary
progression. Their common strict price fits in 32 times the cofactor. -/
theorem triplingAgreement_of_twentySevenShift {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 86093442 = 63685825) (hprice : 32 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (v + 27) := by
  symm
  simpa only [one_mul, add_zero, Nat.div_one] using
    triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
      clock29Shift27Checked hres hprice hbelow

private def clock29LowerOffset (D : ℕ) : ℕ :=
  if D = 14 ∨ D = 16 ∨ D = 17 then 2 else if D = 15 then 101 else
    if D = 18 then 5 else if D = 19 then 26 else if D = 20 then 6176 else if D = 21 then 1802 else
    if D = 22 then 1073 else if D = 23 ∨ D = 24 then 80534 else if D = 25 then 264242 else 1

private def clock29LowerExcess (D : ℕ) : ℕ :=
  if D = 13 then 1 else if D = 14 then 2 else 0

private def clock29LowerDenominatorExponent (D : ℕ) : ℕ :=
  if D = 15 then 5 else if D = 16 ∨ D = 17 then 2 else if D = 18 ∨ D = 19 then 1 else
    if D = 20 then 7 else if D = 21 ∨ D = 23 ∨ D = 24 then 8 else
    if D = 22 then 6 else if D = 25 then 11 else 0

def triplingClockTwentyNineShallowMiddlePrice (D : ℕ) : ℕ :=
  if 20 ≤ D then 2 ^ 11 else 2 ^ 14

private theorem clock29Reference : ∀ D : Fin 26, 11 ≤ D.val →
    clock29LowerDenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 29 (clock29LowerDenominatorExponent D.val)
        (clock29LowerExcess D.val) (clock29LowerOffset D.val) 1 := by decide

theorem triplingClockTwentyNineShallowMiddleLanding {D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) :
    shortcutStep^[29] u = (clock29LowerOffset D + 3 ^ clock29LowerExcess D * v) /
      3 ^ clock29LowerDenominatorExponent D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (29 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock29Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock29Budget : ∀ D : Fin 26, 11 ≤ D.val →
    3 ^ D.val * triplingClockTwentyNineShallowMiddlePrice D.val ≤ 2 ^ (D.val - 3 + 29) := by decide

private theorem clock29Price {d D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) :
    triplingClockTwentyNineShallowMiddlePrice D * v ≤ 2 ^ d * u := by
  have hcoeff := (clock29Budget ⟨D, by omega⟩ hmin).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 29 ≤ d + 29))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 29) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock29ShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 25) (hv : Odd v)
    (h8 : v % 13122 = 4759) (h10 : v % 118098 = 31003)
    (h13res : 20 ≤ D → v % 3188646 = 3101551) (h16res : 19 ≤ D → v % 86093442 = 63685825)
    (h18res : D = 25 → v % 774840978 = 752433361) (hprice : triplingClockTwentyNineShallowMiddlePrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((clock29LowerOffset D + 3 ^ clock29LowerExcess D * v) / 3 ^ clock29LowerDenominatorExponent D) := by
  by_cases hlate : 20 ≤ D
  · have hb : 2 ^ 11 * v ≤ b := by
      simpa only [triplingClockTwentyNineShallowMiddlePrice, ite_eq_left hlate] using hprice
    have h13 := h13res hlate
    have h16 := h16res (by omega)
    have hy : P v ↔ P ((6176 + v) / 2187) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 6176] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock29CommonChecked h13 hb hbelow
    have h21 : P v ↔ P ((1802 + v) / 6561) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 6176, Nat.add_comm v 1802] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock29D21Checked h13 hb hbelow
    have h22 : P v ↔ P ((1073 + v) / 729) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 6176, Nat.add_comm v 1073] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock29D22Checked h13 hb hbelow
    have hmid : P v ↔ P ((80534 + v) / 6561) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 6176, Nat.add_comm v 80534] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock29D23Checked h16 hb hbelow
    have hend (h : D = 25) : P v ↔ P ((264242 + v) / 177147) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 6176, Nat.add_comm v 264242] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock29D25Checked (h18res h) hb hbelow
    interval_cases D <;> norm_num [clock29LowerOffset, clock29LowerExcess, clock29LowerDenominatorExponent]
    all_goals first | exact hy | exact h21 | exact h22 | exact hmid | exact hend rfl
  have hb : 2 ^ 14 * v ≤ b := by
    simpa only [triplingClockTwentyNineShallowMiddlePrice, ite_eq_right hlate] using hprice
  have h7 : v % 4374 = 385 := by rw [← Nat.mod_mod_of_dvd v (by decide : 4374 ∣ 13122), h8]
  have h9 : v % 39366 = 31003 := by rw [← Nat.mod_mod_of_dvd v (by decide : 39366 ∣ 118098), h10]
  have h11 : P v ↔ P (1 + v) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 1] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock29PlusOneChecked h9 hb hbelow
  have h13 : P v ↔ P (1 + 3 * v) := by
    have he : Even (1 + 3 * v) := by rw [Nat.even_iff]; have hmod := Nat.odd_iff.mp hv; omega
    have hstep : shortcutStep v = shortcutStep (1 + 3 * v) := by
      simp only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv), ite_eq_left he, Nat.add_comm (3 * v) 1]
    have hh := (hp (1 + 3 * v)).symm
    rw [← hstep] at hh
    exact (hp v).trans hh
  have h14 : P v ↔ P (2 + 9 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (9 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock29MixedZeroChecked h7 hb hbelow
  have h15 : P v ↔ P ((101 + v) / 243) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 101] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock29D15Checked h10 hb hbelow
  have h16 : P v ↔ P ((2 + v) / 9) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock29D16Checked h8 hb hbelow
  have h18res' : v % 18 = 7 := by rw [← Nat.mod_mod_of_dvd v (by decide : 18 ∣ 13122), h8]
  have h18 : P v ↔ P ((5 + v) / 3) := by
    have hlOdd : Odd ((2 + v) / 9) := by rw [Nat.odd_iff]; omega
    have hrEven : Even ((5 + v) / 3) := by rw [Nat.even_iff]; omega
    have hstep : shortcutStep ((2 + v) / 9) = shortcutStep ((5 + v) / 3) := by
      simp only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hlOdd), ite_eq_left hrEven]
      omega
    have hh := (hp ((5 + v) / 3)).symm
    rw [← hstep] at hh
    exact h16.trans ((hp _).trans hh)
  have h19 (h : D = 19) : P v ↔ P ((26 + v) / 3) := by
    have hres := h16res (by omega)
    have hp32 : 32 * v ≤ b := by norm_num at hb; omega
    have hc := triplingAgreement_of_twentySevenShift hp hW hres hp32 hbelow
    have hm : v % 6 = 1 := by rw [← Nat.mod_mod_of_dvd v (by decide : 6 ∣ 86093442), hres]
    have hlOdd : Odd ((26 + v) / 3) := by rw [Nat.odd_iff]; omega
    have hrEven : Even (v + 27) := by rw [Nat.even_iff]; have hmod := Nat.odd_iff.mp hv; omega
    have hstep : shortcutStep ((26 + v) / 3) = shortcutStep (v + 27) := by
      simp only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hlOdd), ite_eq_left hrEven]
      omega
    have hh := (hp ((26 + v) / 3)).symm
    rw [hstep] at hh
    exact hc.trans ((hp _).trans hh)
  have hDle : D ≤ 19 := by omega
  interval_cases D <;> norm_num [clock29LowerOffset, clock29LowerExcess, clock29LowerDenominatorExponent]
  all_goals first | exact h11 | exact h13 | exact h14 | exact h15 | exact h16 | exact h18 | exact h19 rfl

theorem triplingAgreement_of_clockTwentyNineShallowMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 11 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 29 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 29 * v by positivity)) hshape
  have h8 : v % 13122 = 4759 :=
    triplingUpperCofactorResidue (m := 8) (r := 4759) (by omega) (by decide) hshape hv (by decide)
  have h10 : v % 118098 = 31003 :=
    triplingUpperCofactorResidue (m := 10) (r := 31003) (by omega) (by decide) hshape hv (by decide)
  have h13res (h : 20 ≤ D) : v % 3188646 = 3101551 :=
    triplingUpperCofactorResidue (m := 13) (r := 3101551) (by omega) (by decide) hshape hv (by decide)
  have h16res (h : 19 ≤ D) : v % 86093442 = 63685825 :=
    triplingUpperCofactorResidue (m := 16) (r := 63685825) (by omega) (by decide) hshape hv (by decide)
  have h18res (h : D = 25) : v % 774840978 = 752433361 :=
    triplingUpperCofactorResidue (m := 18) (r := 752433361) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock29MiddleLabel hp (shortcutFork_halvings d u)).trans
    (clock29MiddleLabel hp (triplingClockTwentyNineShallowMiddleLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 29) hphase hshape
  have hcmp := clock29ShallowComparison hp hW hDlo hDhi hv h8 h10 h13res h16res h18res
    (clock29Price hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingAgreement_of_upperZeroRationalReference
#print axioms triplingAgreement_of_minusFortySevenAtNine
#print axioms triplingAgreement_of_twentySevenShift
#print axioms triplingClockTwentyNineShallowMiddleLanding
#print axioms triplingAgreement_of_clockTwentyNineShallowMiddle

end CollatzConjecture
