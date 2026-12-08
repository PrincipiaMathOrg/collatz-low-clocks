import Collatz.Ledger.TriplingClockThirtyThreeShallowMiddle

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 650000

private theorem clock32MiddleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The rational references 379/81 and 370/9 have adjacent integer
landings and the same effective number of odd steps. -/
theorem triplingPositive_twoToOne_of_rationalEntry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b c n v : ℕ}
    (hc : 81 * c = 2 ^ (14 + n) * v + 379) (hcMod : c % 9 = 1)
    (hprice : W c < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 27 * (2 ^ n * v)) ↔ P (1 + 27 * (2 ^ n * v)) := by
  let z := 2 ^ n * v
  have hpow : 2 ^ (14 + n) * v = 2 ^ 14 * z := by rw [pow_add, mul_assoc]
  rw [hpow] at hc
  have hcPos : 0 < c := by omega
  have hc' : (81 : ℤ) * (c : ℤ) = 16384 * (z : ℤ) + 379 := by exact_mod_cast hc
  have hl : (3 : ℤ) ^ 4 * (c : ℤ) = 379 + 2 ^ (14 + 0 : ℕ) * (z : ℤ) := by
    norm_num
    omega
  have hr : (3 : ℤ) ^ 2 * ((9 * c - 1 : ℕ) : ℤ) = 370 + 2 ^ (14 + 0 : ℕ) * (z : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]
    push_cast
    omega
  have hL := triplingRationalReplay_scaled (m := 4) (k := 0) (g := 14) (E := 3)
    (A := 2) (a := 379) (by decide) hl (by decide) (by decide)
  have hR := triplingRationalReplay_scaled (m := 2) (k := 0) (g := 14) (E := 3)
    (A := 1) (a := 370) (by decide) hr (by decide) (by decide)
  simp only [pow_zero, one_mul, show (3 : ℕ) ^ 3 = 27 by decide] at hL hR
  exact (clock32MiddleLabel hp hL).symm.trans ((hbelow c hcPos hcMod hprice).trans (clock32MiddleLabel hp hR))

private def clock32LateInitialSteps : List EarlySignedStep :=
  [⟨22150188, 15, 0, 2, true, 1, 15, false⟩,
   ⟨32446, 4, 1, 0, false, 15, 4, false⟩,
   ⟨64891, 5, 1, 0, false, 4, 5, false⟩,
   ⟨11074752, 14, 0, 3, true, 5, 14, false⟩]

private def clock32LateContinuationSteps : List EarlySignedStep :=
  [⟨197811, 9, 0, 2, true, 1, 9, true⟩,
   ⟨98910, 8, 0, 2, true, 9, 8, true⟩,
   ⟨12662082, 15, 0, 4, true, 8, 15, true⟩]

private theorem clock32MixedOneChecked :
    earlySignedCheck ⟨2 ^ 14 * 1415, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 1415 4374 27 2 1)
      0 (12, 0) (triplingDividedCofactorArm 1415 4374 1 0 1)
      [⟨45280, 6, 1, 0, false, 0, 5, false⟩,
       ⟨1931940, 13, 0, 2, true, 0, 7, false⟩] = true := by decide

private theorem clock32OneZeroChecked :
    earlySignedCheck ⟨2 ^ 14 * 1415, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 1415 4374 9 2 1)
      0 (5, 0) (triplingDividedCofactorArm 1415 4374 27 2 1)
      [⟨15094, 6, 0, 0, true, 0, 5, false⟩] = true := by decide

private theorem clock32OnePureTwoChecked :
    earlySignedCheck ⟨2 ^ 14 * 1415, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 1415 4374 9 0 1)
      0 (15, 1) (triplingDividedCofactorArm 1415 4374 27 2 1)
      [⟨7727913, 15, 0, 3, false, 0, 14, false⟩] = true := by decide

private theorem clock32D15Checked :
    earlySignedCheck ⟨2 ^ 18 * 276977, 2 ^ 18 * 354294⟩ (triplingDividedCofactorArm 276977 354294 1 34 9)
      0 (13, 1) (triplingDividedCofactorArm 276977 354294 1 0 1)
      [⟨4668715, 13, 0, 0, true, 1, 13, false⟩,
       ⟨2334358, 12, 0, 0, true, 13, 12, false⟩,
       ⟨4668597, 13, 0, 4, true, 12, 13, true⟩] = true := by decide

private theorem clock32D16Checked :
    earlySignedCheck ⟨2 ^ 14 * 1415, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 1415 4374 1 1 3)
      0 (6, 1) (triplingDividedCofactorArm 1415 4374 1 0 1)
      [⟨241545, 10, 0, 1, false, 1, 10, false⟩,
       ⟨3864600, 14, 0, 2, false, 10, 14, false⟩,
       ⟨2173834, 10, 2, 0, false, 14, 10, false⟩,
       ⟨7729156, 15, 0, 0, false, 10, 15, false⟩,
       ⟨15096, 6, 0, 1, true, 15, 6, false⟩] = true := by decide

private theorem clock32D18Checked :
    earlySignedCheck ⟨2 ^ 14 * 1415, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 1415 4374 9 8 1)
      0 (8, 1) (triplingDividedCofactorArm 1415 4374 1 0 1)
      [⟨241545, 10, 0, 1, false, 1, 10, false⟩,
       ⟨483094, 11, 0, 0, true, 10, 11, false⟩,
       ⟨120774, 9, 0, 1, true, 11, 9, false⟩,
       ⟨5662, 3, 1, 0, true, 9, 3, false⟩,
       ⟨60402, 8, 0, 1, true, 3, 8, false⟩] = true := by decide

private theorem clock32CommonChecked :
    earlySignedCheck ⟨2 ^ 14 * 985565, 2 ^ 14 * 1062882⟩ (triplingDividedCofactorArm 985565 1062882 1 772 2187)
      0 (5, 1) (triplingDividedCofactorArm 985565 1062882 1 0 1)
      (clock32LateInitialSteps ++
        [⟨21636, 5, 0, 2, true, 14, 5, true⟩]) = true := by decide

private theorem clock32D22Checked :
    earlySignedCheck ⟨2 ^ 14 * 985565, 2 ^ 14 * 1062882⟩ (triplingDividedCofactorArm 985565 1062882 1 205 81)
      0 (14, 1) (triplingDividedCofactorArm 985565 1062882 1 0 1)
      clock32LateInitialSteps = true := by decide

private theorem clock32D23Checked :
    earlySignedCheck ⟨2 ^ 14 * 45626609, 2 ^ 14 * 86093442⟩ (triplingDividedCofactorArm 45626609 86093442 1 10978 729)
      0 (15, 1) (triplingDividedCofactorArm 45626609 86093442 1 772 2187)
      clock32LateContinuationSteps = true := by decide

private theorem clock32D25Checked :
    earlySignedCheck ⟨2 ^ 14 * 45626609, 2 ^ 14 * 86093442⟩ (triplingDividedCofactorArm 45626609 86093442 1 57634 19683)
      0 (2, 1) (triplingDividedCofactorArm 45626609 86093442 1 772 2187)
      (clock32LateContinuationSteps ++
        [⟨98928, 8, 0, 3, true, 15, 8, true⟩,
         ⟨1548, 2, 0, 2, false, 8, 2, true⟩]) = true := by decide

private theorem clock32D19EvenChecked :
    earlySignedCheck ⟨2 ^ 14 * 276977, 2 ^ 14 * 708588⟩ (triplingDividedCofactorArm 276977 708588 3 11 1)
      0 (12, 0) (triplingDividedCofactorArm 276977 708588 1 0 1)
      [⟨4668715, 14, 0, 0, true, 0, 12, false⟩,
       ⟨2334358, 13, 0, 0, true, 4, 3, false⟩,
       ⟨4668762, 14, 0, 1, true, 13, 14, false⟩] = true := by decide

private theorem clock32D19OddChecked :
    earlySignedCheck ⟨2 ^ 14 * 4174211, 2 ^ 14 * 6377292⟩ (triplingDividedCofactorArm 4174211 6377292 3 11 1)
      0 (2, 0) (triplingDividedCofactorArm 4174211 6377292 1 0 1)
      [⟨1649071, 7, 3, 0, true, 0, 5, false⟩,
       ⟨31271266, 16, 0, 0, false, 0, 9, false⟩,
       ⟨31271274, 16, 0, 2, true, 12, 12, false⟩,
       ⟨7817824, 14, 0, 0, false, 5, 3, false⟩,
       ⟨5565619, 4, 6, 0, true, 10, 0, false⟩] = true := by decide

private def clock32LowerOffset (D : ℕ) : ℕ :=
  if D = 14 ∨ D = 16 ∨ D = 17 then 1 else if D = 15 then 34 else if D = 18 then 8 else
    if D = 19 then 11 else if D = 20 ∨ D = 21 then 772 else if D = 22 then 205 else
      if D = 23 ∨ D = 24 then 10978 else if D = 25 then 57634 else 2

private def clock32LowerExcess (D : ℕ) : ℕ :=
  if D = 15 ∨ D = 16 ∨ D = 17 ∨ 20 ≤ D then 0 else if D = 13 ∨ D = 14 then 3 else
    if D = 19 then 1 else 2

private def clock32LowerDenominatorExponent (D : ℕ) : ℕ :=
  if D = 15 then 2 else if D = 16 ∨ D = 17 then 1 else if D = 20 ∨ D = 21 then 7 else
    if D = 22 then 4 else if D = 23 ∨ D = 24 then 6 else if D = 25 then 9 else 0

def triplingClockThirtyTwoShallowMiddlePrice (D : ℕ) : ℕ :=
  if D = 15 then 2 ^ 18 else 2 ^ 14

private theorem clock32Reference : ∀ D : Fin 26, 11 ≤ D.val →
    clock32LowerDenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 32 (clock32LowerDenominatorExponent D.val)
        (clock32LowerExcess D.val) (clock32LowerOffset D.val) 1 := by decide

theorem triplingClockThirtyTwoShallowMiddleLanding {D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 32 * v) :
    shortcutStep^[32] u = (clock32LowerOffset D + 3 ^ clock32LowerExcess D * v) /
      3 ^ clock32LowerDenominatorExponent D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (32 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock32Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock32Budget : ∀ D : Fin 26, 11 ≤ D.val →
    3 ^ D.val * triplingClockThirtyTwoShallowMiddlePrice D.val ≤ 2 ^ (D.val - 3 + 32) := by decide

private theorem clock32Price {d D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 32 * v) :
    triplingClockThirtyTwoShallowMiddlePrice D * v ≤ 2 ^ d * u := by
  have hcoeff := (clock32Budget ⟨D, by omega⟩ hmin).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 32 ≤ d + 32))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 32) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock32RefineOddModulus {a s v r : ℕ} (ha : a < s) (ha4 : a % 4 = 1)
    (hs4 : s % 4 = 2) (hr : r ≤ 1) (hv : v % s = a) (hv4 : v % 4 = 1 + 2 * r) :
    v % (2 * s) = a + s * r := by
  let t := v / s
  have hv' : v = a + s * t := by rw [← hv]; exact (Nat.mod_add_div _ _).symm
  have ht4 : v % 4 = 1 + 2 * (t % 2) := by
    rw [hv', Nat.add_mod, Nat.mul_mod s t 4, ha4, hs4]
    omega
  have ht : t % 2 = r := Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2 : ℕ))
    (Nat.add_left_cancel (ht4.symm.trans hv4))
  have ht' : t = r + 2 * (t / 2) := by rw [← ht]; exact (Nat.mod_add_div _ _).symm
  have hsplit : v = a + s * r + (2 * s) * (t / 2) := hv'.trans (by
    nth_rw 1 [ht']
    ring)
  have hsmall : a + s * r < 2 * s := by
    have hbound : s * r ≤ s := by simpa only [mul_one] using Nat.mul_le_mul_left s hr
    omega
  rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]

private theorem clock32OddResidueFour {r : ℕ} (h4 : r < 4) (h2 : r % 2 = 1) (hne : r ≠ 1) : r = 3 := by omega

private theorem clock32D19 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (h11 : v % 354294 = 276977) (h13 : v % 3188646 = 985565)
    (hprice : 2 ^ 14 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (11 + 3 * v) := by
  by_cases he : v % 4 = 1
  · have hr : v % 708588 = 276977 :=
      clock32RefineOddModulus (r := 0) (by decide) (by decide) (by decide) (by decide) h11 he
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (3 * v) 11] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock32D19EvenChecked hr hprice hbelow
  · have hm2 : (v % 4) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd v (by decide : 2 ∣ 4)]
      exact Nat.odd_iff.mp hv
    have ho := clock32OddResidueFour (Nat.mod_lt _ (by decide : 0 < 4)) hm2 he
    have hr : v % 6377292 = 4174211 :=
      clock32RefineOddModulus (r := 1) (by decide) (by decide) (by decide) (by decide) h13 ho
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (3 * v) 11] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock32D19OddChecked hr hprice hbelow

private theorem clock32ShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (hwide : v % 354294 = 276977)
    (h12res : 20 ≤ D → v % 1062882 = 985565) (h13res : D = 19 → v % 3188646 = 985565)
    (h16res : 23 ≤ D → v % 86093442 = 45626609)
    (hprice : triplingClockThirtyTwoShallowMiddlePrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((clock32LowerOffset D + 3 ^ clock32LowerExcess D * v) / 3 ^ clock32LowerDenominatorExponent D) := by
  by_cases h15 : D = 15
  · subst D
    have hb : 2 ^ 18 * v ≤ b := by simpa only [triplingClockThirtyTwoShallowMiddlePrice, ite_true] using hprice
    norm_num [clock32LowerOffset, clock32LowerExcess, clock32LowerDenominatorExponent]
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 34] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock32D15Checked hwide hb hbelow
  have hb : 2 ^ 14 * v ≤ b := by simpa only [triplingClockThirtyTwoShallowMiddlePrice, ite_eq_right h15] using hprice
  by_cases hlate : 20 ≤ D
  · have hy : P v ↔ P ((772 + v) / 2187) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 772] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock32CommonChecked (h12res hlate) hb hbelow
    have h22 : P v ↔ P ((205 + v) / 81) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 205] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock32D22Checked (h12res hlate) hb hbelow
    have hmid (h : 23 ≤ D) : P v ↔ P ((10978 + v) / 729) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 772, Nat.add_comm v 10978] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock32D23Checked (h16res h) hb hbelow
    have hend (h : 23 ≤ D) : P v ↔ P ((57634 + v) / 19683) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 772, Nat.add_comm v 57634] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock32D25Checked (h16res h) hb hbelow
    interval_cases D <;> norm_num [clock32LowerOffset, clock32LowerExcess, clock32LowerDenominatorExponent]
    all_goals first | exact hy | exact h22 | exact hmid (by decide) | exact hend (by decide)
  have hres : v % 4374 = 1415 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 4374 ∣ 354294), hwide]
  have h1 : P v ↔ P (2 + 27 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (27 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock32MixedOneChecked hres hb hbelow
  have h0 : P v ↔ P (2 + 9 * v) := h1.trans (by
    simpa only [Nat.div_one, Nat.add_comm (27 * v) 2, Nat.add_comm (9 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock32OneZeroChecked hres hb hbelow)
  have h2 : P v ↔ P (9 * v) := h1.trans (by
    simpa only [add_zero, Nat.div_one, Nat.add_comm (27 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock32OnePureTwoChecked hres hb hbelow)
  have h14 : P v ↔ P (1 + 27 * v) := h2.trans (by
    simpa [triplingMixedPhaseLabel] using
      (triplingRationalBridgePhase hp (X := v) (n := 0) (E := 3) (i := 2) hv (by decide)).symm)
  have h16 : P v ↔ P ((1 + v) / 3) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 1] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock32D16Checked hres hb hbelow
  have h18 : P v ↔ P (8 + 9 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (9 * v) 8] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock32D18Checked hres hb hbelow
  have h19 (h : D = 19) := clock32D19 hp hW hv hwide (h13res h) hb hbelow
  have hDle : D ≤ 19 := by omega
  interval_cases D <;> norm_num [clock32LowerOffset, clock32LowerExcess, clock32LowerDenominatorExponent]
  all_goals first | exact h0 | exact h1 | exact h14 | exact h16 | exact h18 | exact h19 rfl | exact (h15 rfl).elim

theorem triplingAgreement_of_clockThirtyTwoShallowMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 11 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 32 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 32 * v by positivity)) hshape
  have hwide : v % 354294 = 276977 :=
    triplingUpperCofactorResidue (m := 11) (r := 276977) hDlo (by decide) hshape hv (by decide)
  have h12res (h : 20 ≤ D) : v % 1062882 = 985565 :=
    triplingUpperCofactorResidue (m := 12) (r := 985565) (by omega) (by decide) hshape hv (by decide)
  have h13res (h : D = 19) : v % 3188646 = 985565 :=
    triplingUpperCofactorResidue (m := 13) (r := 985565) (by omega) (by decide) hshape hv (by decide)
  have h16res (h : 23 ≤ D) : v % 86093442 = 45626609 :=
    triplingUpperCofactorResidue (m := 16) (r := 45626609) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock32MiddleLabel hp (shortcutFork_halvings d u)).trans
    (clock32MiddleLabel hp (triplingClockThirtyTwoShallowMiddleLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 32) hphase hshape
  have hcmp := clock32ShallowComparison hp hW hDlo hDhi hv hwide h12res h13res h16res
    (clock32Price hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingPositive_twoToOne_of_rationalEntry
#print axioms triplingClockThirtyTwoShallowMiddleLanding
#print axioms triplingAgreement_of_clockThirtyTwoShallowMiddle

end CollatzConjecture
