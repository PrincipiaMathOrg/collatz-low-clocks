import Collatz.Ledger.TriplingClockThirtyTwoShallowMiddle

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 650000

private theorem clock31MiddleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock31PureLanding {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {E v : ℕ} (hE : 1 ≤ E) (hv : Odd v) : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
  simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using
    triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)

/-- The lower reference remains rational at clock ten while the upper
reference reaches one. The helper compares a divided landing to a positive phase. -/
theorem triplingPositive_of_rationalNinetyEight {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b c n v : ℕ} (hv : Odd v)
    (hc : 243 * c = 2 ^ (10 + n) * v + 98) (hcMod : c % 9 = 1)
    (hprice : W c < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P ((2 + 2 ^ n * v) / 3) ↔ P (triplingMixedPhaseLabel v (n / 2) (n % 2)) := by
  let z := 2 ^ n * v
  have hpow : 2 ^ (10 + n) * v = 2 ^ 10 * z := by rw [pow_add, mul_assoc]
  rw [hpow] at hc
  have hcPos : 0 < c := by omega
  have hc' : (243 : ℤ) * (c : ℤ) = 1024 * (z : ℤ) + 98 := by exact_mod_cast hc
  have hl : (3 : ℤ) ^ 5 * (c : ℤ) = 98 + 2 ^ (10 + 0 : ℕ) * (z : ℤ) := by
    norm_num
    omega
  have hr : (3 : ℤ) ^ 3 * ((9 * c - 1 : ℕ) : ℤ) = 71 + 2 ^ (10 + 0 : ℕ) * (z : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]
    push_cast
    omega
  have hL := triplingRationalReplay_scaled (m := 5) (k := 1) (g := 10) (E := 0)
    (A := 2) (a := 98) (by decide) hl (by decide) (by decide)
  have hR := triplingRationalReplay_scaled (m := 3) (k := 0) (g := 10) (E := 1)
    (A := 1) (a := 71) (by decide) hr (by decide) (by decide)
  simp only [pow_zero, one_mul, pow_one] at hL hR
  have hleft : shortcutStep^[10] c = (2 + z) / 3 := by
    rw [← hL, Nat.mul_div_cancel_left _ (by decide : 0 < (3 : ℕ))]
  have hphase : P (1 + 3 * z) ↔ P (triplingMixedPhaseLabel v (n / 2) (n % 2)) := by
    convert triplingRationalBridgePhase hp (X := v) (n := n) (E := 1) (i := n / 2) hv (by omega)
      using 2
    dsimp [z]
    ring
  exact (clock31MiddleLabel hp hleft).symm.trans
    ((hbelow c hcPos hcMod hprice).trans ((clock31MiddleLabel hp hR).trans hphase))

private def clock31SharedLightSteps : List EarlySignedStep :=
  [⟨1587862, 11, 2, 0, true, 1, 11, false⟩,
   ⟨1411434, 14, 0, 2, true, 11, 14, false⟩]

private def clock31LatePrefix : List EarlySignedStep :=
  clock31SharedLightSteps ++ [⟨2757, 5, 0, 1, true, 14, 5, true⟩]

private theorem clock31PureOneChecked :
    earlySignedCheck ⟨2 ^ 14 * 643, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 643 4374 3 0 1)
      0 (5, 1) (triplingDividedCofactorArm 643 4374 1 0 1)
      [⟨3430, 5, 0, 0, false, 1, 5, false⟩] = true := by decide

private theorem clock31OneMixedChecked :
    earlySignedCheck ⟨2 ^ 14 * 643, 2 ^ 14 * 4374⟩ (triplingDividedCofactorArm 643 4374 27 2 1)
      0 (13, 0) (triplingDividedCofactorArm 643 4374 3 0 1)
      [⟨1755945, 14, 0, 3, false, 1, 14, false⟩] = true := by decide

private theorem clock31D15Checked :
    earlySignedCheck ⟨2 ^ 19 * 22513, 2 ^ 19 * 354294⟩ (triplingDividedCofactorArm 22513 354294 1 59 27)
      0 (14, 1) (triplingDividedCofactorArm 22513 354294 1 0 1)
      [⟨94870, 11, 0, 0, true, 1, 11, false⟩,
       ⟨758970, 14, 0, 4, true, 11, 14, true⟩] = true := by decide

private theorem clock31D16Checked :
    earlySignedCheck ⟨2 ^ 14 * 9391, 2 ^ 14 * 13122⟩ (triplingDividedCofactorArm 9391 13122 1 2 3)
      0 (11, 1) (triplingDividedCofactorArm 9391 13122 1 0 1)
      [⟨1068498, 11, 0, 3, true, 1, 11, false⟩] = true := by decide

private theorem clock31D19Checked :
    earlySignedCheck ⟨2 ^ 14 * 376807, 2 ^ 14 * 3188646⟩ (triplingDividedCofactorArm 376807 3188646 1 7 1)
      0 (12, 1) (triplingDividedCofactorArm 376807 3188646 1 0 1)
      (clock31SharedLightSteps ++
        [⟨352864, 12, 0, 0, false, 14, 12, false⟩,
         ⟨1058590, 12, 1, 0, true, 12, 12, false⟩]) = true := by decide

private theorem clock31CommonChecked :
    earlySignedCheck ⟨2 ^ 13 * 376807, 2 ^ 13 * 3188646⟩ (triplingDividedCofactorArm 376807 3188646 1 1544 2187)
      0 (6, 1) (triplingDividedCofactorArm 376807 3188646 1 0 1)
      (clock31LatePrefix ++
        [⟨5517, 6, 0, 2, true, 5, 6, true⟩]) = true := by decide

private theorem clock31D22Checked :
    earlySignedCheck ⟨2 ^ 13 * 376807, 2 ^ 13 * 3188646⟩ (triplingDividedCofactorArm 376807 3188646 1 329 243)
      0 (5, 1) (triplingDividedCofactorArm 376807 3188646 1 0 1)
      clock31LatePrefix = true := by decide

private theorem clock31D23Checked :
    earlySignedCheck ⟨2 ^ 13 * 19508683, 2 ^ 13 * 28697814⟩ (triplingDividedCofactorArm 19508683 28697814 1 21227 2187)
      0 (8, 1) (triplingDividedCofactorArm 19508683 28697814 1 1544 2187)
      [⟨126873, 8, 0, 3, true, 1, 8, true⟩,
       ⟨63450, 7, 0, 3, true, 8, 7, true⟩,
       ⟨496, 0, 0, 0, false, 7, 0, true⟩,
       ⟨126927, 8, 0, 4, true, 0, 8, true⟩] = true := by decide

private theorem clock31D25Checked :
    earlySignedCheck ⟨2 ^ 13 * 48206497, 2 ^ 13 * 86093442⟩ (triplingDividedCofactorArm 48206497 86093442 1 95585 59049)
      0 (1, 1) (triplingDividedCofactorArm 48206497 86093442 1 1544 2187)
      [⟨104499, 8, 0, 2, true, 1, 8, true⟩,
       ⟨6688656, 14, 0, 4, true, 8, 14, true⟩,
       ⟨52272, 7, 0, 3, true, 14, 7, true⟩,
       ⟨819, 1, 0, 2, false, 7, 1, true⟩] = true := by decide

private theorem clock31D18EvenChecked :
    earlySignedCheck ⟨2 ^ 14 * 5017, 2 ^ 14 * 8748⟩ (triplingDividedCofactorArm 5017 8748 3 5 1)
      0 (10, 0) (triplingDividedCofactorArm 5017 8748 1 0 1)
      [⟨26757, 6, 0, 3, true, 0, 4, false⟩,
       ⟨428256, 10, 0, 2, false, 1, 5, false⟩,
       ⟨15417226, 12, 2, 0, true, 10, 12, false⟩,
       ⟨13704204, 15, 0, 1, true, 6, 9, false⟩,
       ⟨1713034, 12, 0, 0, true, 13, 10, false⟩] = true := by decide

private theorem clock31D18OddChecked :
    earlySignedCheck ⟨2 ^ 14 * 643, 2 ^ 14 * 8748⟩ (triplingDividedCofactorArm 643 8748 3 5 1)
      0 (7, 0) (triplingDividedCofactorArm 643 8748 1 0 1)
      [⟨164746, 10, 1, 0, false, 2, 10, false⟩,
       ⟨878616, 14, 0, 2, true, 10, 14, false⟩,
       ⟨3862, 3, 2, 0, true, 14, 3, false⟩,
       ⟨27468, 9, 0, 2, true, 2, 8, false⟩] = true := by decide

private def clock31LowerOffset (D : ℕ) : ℕ :=
  if D = 14 then 2 else if D = 15 then 59 else if D = 16 ∨ D = 17 then 2 else if D = 18 then 5 else
    if D = 19 then 7 else if D = 20 ∨ D = 21 then 1544 else if D = 22 then 329 else
      if D = 23 ∨ D = 24 then 21227 else if D = 25 then 95585 else 1

private def clock31LowerExcess (D : ℕ) : ℕ :=
  if D = 15 ∨ D = 16 ∨ D = 17 ∨ 19 ≤ D then 0 else if D = 14 then 3 else if D = 13 then 2 else 1

private def clock31LowerDenominatorExponent (D : ℕ) : ℕ :=
  if D = 15 then 3 else if D = 16 ∨ D = 17 then 1 else if D = 20 ∨ D = 21 then 7 else
    if D = 22 then 5 else if D = 23 ∨ D = 24 then 7 else if D = 25 then 10 else 0

def triplingClockThirtyOneShallowMiddlePrice (D : ℕ) : ℕ :=
  if D = 15 then 2 ^ 19 else if 20 ≤ D then 2 ^ 13 else 2 ^ 14

private theorem clock31Reference : ∀ D : Fin 26, 11 ≤ D.val →
    clock31LowerDenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 31 (clock31LowerDenominatorExponent D.val)
        (clock31LowerExcess D.val) (clock31LowerOffset D.val) 1 := by decide

theorem triplingClockThirtyOneShallowMiddleLanding {D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 31 * v) :
    shortcutStep^[31] u = (clock31LowerOffset D + 3 ^ clock31LowerExcess D * v) /
      3 ^ clock31LowerDenominatorExponent D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (31 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock31Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock31Budget : ∀ D : Fin 26, 11 ≤ D.val →
    3 ^ D.val * triplingClockThirtyOneShallowMiddlePrice D.val ≤ 2 ^ (D.val - 3 + 31) := by decide

private theorem clock31Price {d D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 31 * v) :
    triplingClockThirtyOneShallowMiddlePrice D * v ≤ 2 ^ d * u := by
  have hcoeff := (clock31Budget ⟨D, by omega⟩ hmin).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 31 ≤ d + 31))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 31) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock31ParityResidues {v : ℕ} (hr : v % 4374 = 643) :
    (v % 4 = 1 → v % 8748 = 5017) ∧ (v % 4 = 3 → v % 8748 = 643) := by
  let t := v / 4374
  have hv : v = 643 + 4374 * t := by rw [← hr]; exact (Nat.mod_add_div _ _).symm
  have hpar : v % 4 = (3 + 2 * (t % 2)) % 4 := by
    rw [hv, Nat.add_mod, Nat.mul_mod 4374 t 4]
    omega
  have hchoose (r : ℕ) (hr : r < 2) : ((3 + 2 * r) % 4 = 1 → r = 1) ∧
      ((3 + 2 * r) % 4 = 3 → r = 0) := by interval_cases r <;> decide
  have hcut : t = t % 2 + 2 * (t / 2) := (Nat.mod_add_div _ _).symm
  have hsplit : v = 643 + 4374 * (t % 2) + 8748 * (t / 2) := hv.trans (by
    nth_rw 1 [hcut]
    ring)
  have h := hchoose (t % 2) (Nat.mod_lt _ (by decide))
  constructor
  · intro hh
    have ht := h.1 (hpar.symm.trans hh)
    rw [hsplit, Nat.add_mul_mod_self_left, ht]
  · intro hh
    have ht := h.2 (hpar.symm.trans hh)
    rw [hsplit, Nat.add_mul_mod_self_left, ht]

private theorem clock31OddResidueFour {r : ℕ} (h4 : r < 4) (h2 : r % 2 = 1) (hne : r ≠ 1) : r = 3 := by omega

private theorem clock31D18 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 4374 = 643) (hprice : 2 ^ 14 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (5 + 3 * v) := by
  obtain ⟨hEven, hOdd⟩ := clock31ParityResidues hr
  by_cases he : v % 4 = 1
  · simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (3 * v) 5] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock31D18EvenChecked (hEven he) hprice hbelow
  · have hm2 : (v % 4) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd v (by decide : 2 ∣ 4)]
      exact Nat.odd_iff.mp hv
    have ho := clock31OddResidueFour (Nat.mod_lt _ (by decide : 0 < 4)) hm2 he
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (3 * v) 5] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock31D18OddChecked (hOdd ho) hprice hbelow

private theorem clock31ShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (hwide : v % 354294 = 22513)
    (h13res : 19 ≤ D → v % 3188646 = 376807) (h15res : 23 ≤ D → v % 28697814 = 19508683)
    (h16res : D = 25 → v % 86093442 = 48206497) (hprice : triplingClockThirtyOneShallowMiddlePrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((clock31LowerOffset D + 3 ^ clock31LowerExcess D * v) / 3 ^ clock31LowerDenominatorExponent D) := by
  by_cases h15 : D = 15
  · subst D
    have hb : 2 ^ 19 * v ≤ b := by simpa only [triplingClockThirtyOneShallowMiddlePrice, ite_true] using hprice
    norm_num [clock31LowerOffset, clock31LowerExcess, clock31LowerDenominatorExponent]
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 59] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock31D15Checked hwide hb hbelow
  by_cases hlate : 20 ≤ D
  · have hb : 2 ^ 13 * v ≤ b := by
      simpa only [triplingClockThirtyOneShallowMiddlePrice, ite_eq_right h15, ite_eq_left hlate] using hprice
    have hR := h13res (by omega : 19 ≤ D)
    have hy : P v ↔ P ((1544 + v) / 2187) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 1544] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock31CommonChecked hR hb hbelow
    have h22 : P v ↔ P ((329 + v) / 243) := by
      simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 329] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock31D22Checked hR hb hbelow
    have hmid (h : 23 ≤ D) : P v ↔ P ((21227 + v) / 2187) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 1544, Nat.add_comm v 21227] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock31D23Checked (h15res h) hb hbelow
    have hend (h : D = 25) : P v ↔ P ((95585 + v) / 59049) := by
      apply hy.trans
      simpa only [one_mul, Nat.add_comm v 1544, Nat.add_comm v 95585] using
        triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
          clock31D25Checked (h16res h) hb hbelow
    interval_cases D <;> norm_num [clock31LowerOffset, clock31LowerExcess, clock31LowerDenominatorExponent]
    all_goals first | exact hy | exact h22 | exact hmid (by decide) | exact hend rfl
  have hb : 2 ^ 14 * v ≤ b := by
    simpa only [triplingClockThirtyOneShallowMiddlePrice, ite_eq_right h15, ite_eq_right hlate] using hprice
  have hres : v % 4374 = 643 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 4374 ∣ 354294), hwide]
  have h8 : v % 13122 = 9391 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 13122 ∣ 354294), hwide]
  have h1 : P v ↔ P (3 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock31PureOneChecked hres hb hbelow
  have hfree : P v ↔ P (1 + 3 * v) := by
    simpa using (clock31PureLanding hp (E := 1) (by decide) hv).symm
  have hpure : P v ↔ P (1 + 9 * v) := h1.trans (by
    simpa using (clock31PureLanding hp (E := 2) (by decide) hv).symm)
  have hm : P v ↔ P (2 + 27 * v) := h1.trans (by
    simpa only [add_zero, Nat.div_one, Nat.add_comm (27 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock31OneMixedChecked hres hb hbelow)
  have h16 : P v ↔ P ((2 + v) / 3) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock31D16Checked h8 hb hbelow
  have h18 := clock31D18 hp hW hv hres hb hbelow
  have h19 (h : 19 ≤ D) : P v ↔ P (7 + v) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 7] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock31D19Checked (h13res h) hb hbelow
  have hDle : D ≤ 19 := by omega
  interval_cases D <;> norm_num [clock31LowerOffset, clock31LowerExcess, clock31LowerDenominatorExponent]
  all_goals first | exact hfree | exact hpure | exact hm | exact h16 | exact h18 | exact h19 (by decide) | exact (h15 rfl).elim

theorem triplingAgreement_of_clockThirtyOneShallowMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 11 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 31 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 31 * v by positivity)) hshape
  have hwide : v % 354294 = 22513 :=
    triplingUpperCofactorResidue (m := 11) (r := 22513) hDlo (by decide) hshape hv (by decide)
  have h13res (h : 19 ≤ D) : v % 3188646 = 376807 :=
    triplingUpperCofactorResidue (m := 13) (r := 376807) (by omega) (by decide) hshape hv (by decide)
  have h15res (h : 23 ≤ D) : v % 28697814 = 19508683 :=
    triplingUpperCofactorResidue (m := 15) (r := 19508683) (by omega) (by decide) hshape hv (by decide)
  have h16res (h : D = 25) : v % 86093442 = 48206497 :=
    triplingUpperCofactorResidue (m := 16) (r := 48206497) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock31MiddleLabel hp (shortcutFork_halvings d u)).trans
    (clock31MiddleLabel hp (triplingClockThirtyOneShallowMiddleLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 31) hphase hshape
  have hcmp := clock31ShallowComparison hp hW hDlo hDhi hv hwide h13res h15res h16res
    (clock31Price hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingPositive_of_rationalNinetyEight
#print axioms triplingClockThirtyOneShallowMiddleLanding
#print axioms triplingAgreement_of_clockThirtyOneShallowMiddle

end CollatzConjecture
