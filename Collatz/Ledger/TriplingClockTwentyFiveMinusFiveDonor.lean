import Collatz.Ledger.TriplingClockTwentyFiveMinusFiveExit

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1000000

private theorem clock25MinusFiveDonor_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y k : ℕ}
    (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hp _)

/-- Any ordinary contact in the affordable negative-phase window can serve
as the left input to the clock-25 minus-five return. -/
theorem triplingClockTwentyFiveMinusFive_cofactorOfDonor
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {b v H a J : ℕ} (ha : 0 < a)
    (hfac : v + 5 = 9 * (2 ^ H * a)) (hres : (2 ^ H * a) % 2187 = 442)
    (hphase : (3 ^ H * a) % 4 = 3) (hJ : 10 ≤ J) (hmax : J + 9 ≤ H)
    (hbudget : 3 * v ≤ 8 * b) (hleft : P v ↔ P (3 ^ J * a - 1))
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((v + 2) / 3) := by
  let z := 2 ^ H * a
  change v + 5 = 9 * z at hfac
  have hz8 : 8 ≤ z := by
    calc
      8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ z := Nat.le_mul_of_pos_right _ ha
  have hzb : 3 * z ≤ b := by omega
  have hY : (v + 2) / 3 = 3 * z - 1 := by omega
  have hright := triplingClockTwentyFiveMinusFive_rightOfProtectedEntry hp hW ha
    (by omega : 1 ≤ H) (rfl : z = 2 ^ H * a) hres hphase (by omega : (32 * z - 23) / 27 < b) hbelow
  have hmid := triplingClockTwentyFiveMinusFive_phaseOfForcedResidue hp hW ha hres hJ hmax hzb hbelow
  rw [hY]
  exact hleft.trans (hmid.symm.trans hright.symm)

theorem triplingAgreement_of_clockTwentyFiveMinusFiveDonor
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {d D u v H a J : ℕ}
    (hd : 19 ≤ d) (hDlo : 25 ≤ D) (hDhi : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (ha : 0 < a) (hfac : v + 5 = 9 * (2 ^ H * a)) (hsigned : (3 ^ H * a) % 4 = 3)
    (hJ : 10 ≤ J) (hmax : J + 9 ≤ H) (hleft : P v ↔ P (3 ^ J * a - 1))
    (hbudget : 3 * v ≤ 8 * (2 ^ d * u)) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hsmall : v % 39366 = 3973 :=
    triplingUpperCofactorResidue (m := 9) (r := 3973) ((by decide : 9 ≤ 25).trans hDlo)
      (by decide) hshape hv (by decide)
  have hres : (2 ^ H * a) % 2187 = 442 := by
    clear * - hsmall hfac
    omega
  have hreturn := triplingClockTwentyFiveMinusFive_cofactorOfDonor hp hW
    ha hfac hres hsigned hJ hmax hbudget hleft hbelow
  have hlarge : v % 1694577218886 = 1576830288847 :=
    triplingUpperCofactorResidue (m := 25) (r := 1576830288847) hDlo (by decide) hshape hv (by decide)
  have hvpos : 0 < v := hv.pos
  have hprice : (65536 * v - 106219) / 177147 < 2 ^ d * u := by
    clear * - hbudget hvpos
    omega
  have hsuffix := triplingAgreement_of_clockTwentyFiveCheapTail hp hW hlarge hprice hbelow
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW hd hDhi hphase (by decide)
    hshape hadm (hsuffix.trans hreturn.symm) hbelow

/-- A contact through the positive reference 19 rejoins the two negative
phase inputs at the positive label 2 on the entire progression. -/
theorem triplingClockTwentyFiveMinusFive_ordinaryDonorOfMod8192
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {N : ℕ} (hN : N % 8192 = 19) : P (N - 5) ↔ P (N - 1) := by
  let k := N / 8192
  have hn : N = 19 + 8192 * k := by
    rw [← hN]
    exact (Nat.mod_add_div N 8192).symm
  have hl : shortcutStep^[13] (N - 5) = 2 + 729 * k := by
    rw [show N - 5 = 14 + 2 ^ 13 * k by omega, shortcutIterate_add_pow]
    rw [show shortcutStep^[13] 14 = 2 by decide, show shortcutSlope 13 14 = 729 by decide]
  have hr : shortcutStep^[13] (N - 1) = 2 + 729 * k := by
    rw [show N - 1 = 18 + 2 ^ 13 * k by omega, shortcutIterate_add_pow]
    rw [show shortcutStep^[13] 18 = 2 by decide, show shortcutSlope 13 18 = 729 by decide]
  exact (clock25MinusFiveDonor_label hp hl).trans (clock25MinusFiveDonor_label hp hr).symm

private theorem clock25MinusFiveDonor_powEvenModFour (k : ℕ) :
    (3 ^ (2 * k) : ℕ) % 4 = 1 := by
  rw [pow_mul, Nat.pow_mod, show (3 ^ 2 : ℕ) % 4 = 1 by decide, one_pow]
  decide

theorem triplingAgreement_of_clockTwentyFiveMinusFiveEvenDonor
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {d D u v H q a : ℕ}
    (hd : 19 ≤ d) (hDlo : 25 ≤ D) (hDhi : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hH : 39 ≤ H) (hE : Even H) (hperiod : H = 3 * q) (ha : 0 < a)
    (hfac : v + 5 = 9 * (2 ^ H * a)) (hN : (3 ^ (2 * q + 2) * a) % 8192 = 19)
    (hbudget : 3 * v ≤ 8 * (2 ^ d * u)) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let N := 3 ^ (2 * q + 2) * a
  change N % 8192 = 19 at hN
  have hN4 : N % 4 = 3 := by
    rw [← Nat.mod_mod_of_dvd N (by decide : 4 ∣ 8192), hN]
  have hNp : (3 ^ (2 * q + 2) : ℕ) % 4 = 1 := by
    rw [show 2 * q + 2 = 2 * (q + 1) by omega, clock25MinusFiveDonor_powEvenModFour]
  have ha4 : a % 4 = 3 := by
    dsimp only [N] at hN4
    rwa [Nat.mul_mod, hNp, one_mul, Nat.mod_mod] at hN4
  have hHp : (3 ^ H : ℕ) % 4 = 1 := by
    obtain ⟨k, rfl⟩ := hE
    rw [← two_mul, clock25MinusFiveDonor_powEvenModFour]
  have hsigned : (3 ^ H * a) % 4 = 3 := by
    rw [Nat.mul_mod, hHp, ha4]
  have hform : v = 2 ^ (3 * q) * (9 * a) - 5 := by
    rw [← hperiod, show 2 ^ H * (9 * a) = 9 * (2 ^ H * a) by ring]
    omega
  have he : shortcutStep^[3 * q] v = N - 5 := by
    rw [hform, shortcut_signedFive_periods_of_positive (by omega) (by positivity),
      show 3 ^ (2 * q) * (9 * a) = N by
        dsimp only [N]
        rw [pow_add, show (3 : ℕ) ^ 2 = 9 by decide]
        ring]
  have hleft := (clock25MinusFiveDonor_label hp he).trans
    (triplingClockTwentyFiveMinusFive_ordinaryDonorOfMod8192 hp hN)
  exact triplingAgreement_of_clockTwentyFiveMinusFiveDonor hp hW hd hDlo hDhi hphase
    hshape hadm hv ha hfac hsigned (by omega : 10 ≤ 2 * q + 2)
    (by omega : 2 * q + 2 + 9 ≤ H) hleft hbudget hbelow

#print axioms triplingClockTwentyFiveMinusFive_cofactorOfDonor
#print axioms triplingAgreement_of_clockTwentyFiveMinusFiveDonor
#print axioms triplingClockTwentyFiveMinusFive_ordinaryDonorOfMod8192
#print axioms triplingAgreement_of_clockTwentyFiveMinusFiveEvenDonor

end CollatzConjecture
