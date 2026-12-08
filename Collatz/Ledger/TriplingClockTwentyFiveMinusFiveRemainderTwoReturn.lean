import Collatz.Ledger.TriplingClockTwentyFiveMinusFiveDonor
import Collatz.Ledger.TriplingClockTwentyFiveMinusFiveRemainderTwo

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1800000

private theorem clock25MinusFiveRemainderTwoLabel {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y clock : ℕ}
    (he : shortcutStep^[clock] x = y) : P x ↔ P y := by
  subst y
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock25MinusFiveRemainderTwoEvenPow (q : ℕ) : (3 ^ (2 * q) : ℕ) % 4 = 1 := by
  rw [pow_mul, Nat.pow_mod, show (3 ^ 2 : ℕ) % 4 = 1 by decide, one_pow]
  decide

/-- A return from the remainder-two label to the next donor phase suffices at
the existing raw allowance. -/
theorem triplingAgreement_of_clockTwentyFiveMinusFiveRemainderTwoWith
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {d D u v H q a : ℕ}
    (hd : 19 ≤ d) (hDlo : 25 ≤ D) (hDhi : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hH : 39 ≤ H) (hodd : Odd H) (hperiod : H = 3 * q + 2) (ha : 0 < a)
    (hfac : v + 5 = 9 * (2 ^ H * a)) (hN4 : (3 ^ (2 * q + 2) * a) % 4 = 1)
    (hcontact : P (4 * (3 ^ (2 * q + 2) * a) - 5) ↔ P (3 * (3 ^ (2 * q + 2) * a) - 1))
    (hbudget : 3 * v ≤ 8 * (2 ^ d * u)) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hNp : (3 ^ (2 * q + 2) : ℕ) % 4 = 1 := by
    rw [show 2 * q + 2 = 2 * (q + 1) by omega, clock25MinusFiveRemainderTwoEvenPow]
  have ha4 : a % 4 = 1 := by
    rwa [Nat.mul_mod, hNp, one_mul, Nat.mod_mod] at hN4
  have hhfact : H = 2 * (H / 2) + 1 := by
    have hmod := Nat.odd_iff.mp hodd
    omega
  have hpH : (3 ^ H : ℕ) % 4 = 3 := by
    rw [hhfact, pow_succ, Nat.mul_mod, clock25MinusFiveRemainderTwoEvenPow]
  have hsigned : (3 ^ H * a) % 4 = 3 := by
    rw [Nat.mul_mod, hpH, ha4]
  have hform : v = 2 ^ (3 * q) * (4 * (9 * a)) - 5 := by
    rw [show 2 ^ (3 * q) * (4 * (9 * a)) = 9 * (2 ^ H * a) by
      rw [hperiod, pow_add]
      ring]
    omega
  have he : shortcutStep^[3 * q] v = 4 * (3 ^ (2 * q + 2) * a) - 5 := by
    rw [hform, shortcut_signedFive_periods_of_positive (by omega) (by positivity),
      show 3 ^ (2 * q) * (4 * (9 * a)) = 4 * (3 ^ (2 * q + 2) * a) by
        rw [pow_add, show (3 : ℕ) ^ 2 = 9 by decide]
        ring]
  have hleft := (clock25MinusFiveRemainderTwoLabel hp he).trans hcontact
  rw [show 3 * (3 ^ (2 * q + 2) * a) = 3 ^ (2 * q + 3) * a by
    rw [show 2 * q + 3 = (2 * q + 2) + 1 by omega, pow_succ]
    ring] at hleft
  exact triplingAgreement_of_clockTwentyFiveMinusFiveDonor hp hW hd hDlo hDhi hphase
    hshape hadm hv ha hfac hsigned (by omega : 10 ≤ 2 * q + 3)
    (by omega : 2 * q + 3 + 9 ≤ H) hleft hbudget hbelow

theorem triplingAgreement_of_clockTwentyFiveMinusFiveRemainderTwoReturn
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {d D u v H q a : ℕ}
    (hd : 19 ≤ d) (hDlo : 25 ≤ D) (hDhi : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hH : 39 ≤ H) (hodd : Odd H) (hperiod : H = 3 * q + 2) (ha : 0 < a)
    (hfac : v + 5 = 9 * (2 ^ H * a))
    (hguard : TriplingClockTwentyFiveMinusFiveRemainderTwoFree (3 ^ (2 * q + 2) * a))
    (hbudget : 3 * v ≤ 8 * (2 ^ d * u)) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hN4 : (3 ^ (2 * q + 2) * a) % 4 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 256), hguard.1]
  exact triplingAgreement_of_clockTwentyFiveMinusFiveRemainderTwoWith hp hW hd hDlo hDhi hphase
    hshape hadm hv hH hodd hperiod ha hfac hN4
    (triplingClockTwentyFiveMinusFive_remainderTwoDonorOfFree hp hguard) hbudget hbelow

#print axioms triplingAgreement_of_clockTwentyFiveMinusFiveRemainderTwoWith
#print axioms triplingAgreement_of_clockTwentyFiveMinusFiveRemainderTwoReturn

end CollatzConjecture
