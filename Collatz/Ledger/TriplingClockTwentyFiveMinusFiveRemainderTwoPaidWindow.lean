import Collatz.Ledger.TriplingClockTwentyFiveMinusFiveRemainderTwoPaid

namespace CollatzConjecture

set_option maxHeartbeats 1000000

/-- A paid negative-phase edge covers either phase after the terminal odd run. -/
theorem triplingAdjacentOdd_of_ternaryOnePaidWindow
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {b C s t : ℕ} (ht : 0 < t)
    (hC : C = 2 ^ s * t) (hs : 8 ≤ s) (hres : (2 * C) % 4782969 = 1)
    (hbudget : 2917 * (2 * C) ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (4 * C - 1) ↔ P (4 * C) := by
  have hpos : 0 < 2 * C := by rw [hC]; positivity
  have hscale : 1458 * 2 ^ (s + 2) * t = 2916 * (2 * C) := by
    rw [hC, pow_add]
    ring
  have hprice : 1458 * 2 ^ (s + 2) * t < b := by
    rw [hscale]
    clear * - hpos hbudget
    omega
  have hnegative := triplingNegativePhase_adjacentLight hp hW (i := s + 2)
    (by omega) ht hprice hbelow
  have he : 3 ^ (s + 2) * t = 3 ^ s * (9 * t) := by rw [pow_add]; ring
  have he' : 3 ^ (s + 2 + 1) * t = 3 * (3 ^ s * (9 * t)) := by
    rw [pow_succ, ← he]
    ring
  rw [he, he'] at hnegative
  have hpaid : 214 * (2 * C) ≤ b :=
    (Nat.mul_le_mul_right _ (by decide : 214 ≤ 2917)).trans hbudget
  exact triplingAdjacentOdd_of_ternaryOnePaidFoldWith hp hW ht hC hnegative hres hpaid hbelow

def TriplingClockTwentyFiveMinusFiveRemainderTwoPaidWindow (N q : ℕ) : Prop :=
  N % 256 = 5 ∧ ∃ j A s t : ℕ, q / 2 + 28 ≤ j ∧ 8 ≤ s ∧ 0 < A ∧ 0 < t ∧
    4 + 243 * (N / 256) = 1 + 4 ^ j * (2 * A) ∧ 3 ^ j * A + 1 = 2 * (2 ^ s * t)

theorem triplingClockTwentyFiveMinusFive_remainderTwoDonorOfPaidWindow
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {b q a : ℕ} (hq : Odd q)
    (hguard : TriplingClockTwentyFiveMinusFiveRemainderTwoPaidWindow (3 ^ (2 * q + 2) * a) q)
    (hraw : 3 * (2 ^ (3 * q + 2) * a) ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (4 * (3 ^ (2 * q + 2) * a) - 5) ↔ P (3 * (3 ^ (2 * q + 2) * a) - 1) := by
  let N := 3 ^ (2 * q + 2) * a
  change TriplingClockTwentyFiveMinusFiveRemainderTwoPaidWindow N q at hguard
  obtain ⟨hb, j, A, s, t, hj, hs, hA, ht, hshape, hterminal⟩ := hguard
  let C := 2 ^ s * t
  change 3 ^ j * A + 1 = 2 * C at hterminal
  have hres := triplingClockTwentyFiveMinusFive_ternaryOneOfPaidFold (by omega : 14 ≤ j) hterminal
  have hbudget := triplingClockTwentyFiveMinusFive_paidFoldBudget (price := 2917) (cut := 28)
    (rfl : N = 3 ^ (2 * q + 2) * a) hb hq hj (by decide) hA hshape hterminal hraw
  have hpair := triplingAdjacentOdd_of_ternaryOnePaidWindow hp hW ht (rfl : C = 2 ^ s * t)
    hs hres hbudget hbelow
  exact triplingClockTwentyFiveMinusFive_remainderTwoDonorOfFoldedPair hp hb hA hshape hterminal hpair

theorem triplingAgreement_of_clockTwentyFiveMinusFiveRemainderTwoPaidWindowReturn
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {d D u v H q a : ℕ}
    (hd : 19 ≤ d) (hDlo : 25 ≤ D) (hDhi : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hH : 39 ≤ H) (hodd : Odd H) (hperiod : H = 3 * q + 2) (ha : 0 < a)
    (hfac : v + 5 = 9 * (2 ^ H * a))
    (hguard : TriplingClockTwentyFiveMinusFiveRemainderTwoPaidWindow (3 ^ (2 * q + 2) * a) q)
    (hbudget : 3 * v ≤ 8 * (2 ^ d * u)) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hN4 : (3 ^ (2 * q + 2) * a) % 4 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 256), hguard.1]
  have hq : Odd q := Nat.odd_iff.mpr (by have hm := Nat.odd_iff.mp hodd; omega)
  have hz8 : 8 ≤ 2 ^ H * a := by
    calc
      8 = (2 : ℕ) ^ 3 := by decide
      _ ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 2 ^ H * a := Nat.le_mul_of_pos_right _ ha
  have hraw : 3 * (2 ^ (3 * q + 2) * a) ≤ 2 ^ d * u := by
    rw [← hperiod]
    omega
  exact triplingAgreement_of_clockTwentyFiveMinusFiveRemainderTwoWith hp hW hd hDlo hDhi hphase
    hshape hadm hv hH hodd hperiod ha hfac hN4
    (triplingClockTwentyFiveMinusFive_remainderTwoDonorOfPaidWindow hp hW hq hguard hraw hbelow) hbudget hbelow

#print axioms triplingAdjacentOdd_of_ternaryOnePaidWindow
#print axioms triplingClockTwentyFiveMinusFive_remainderTwoDonorOfPaidWindow
#print axioms triplingAgreement_of_clockTwentyFiveMinusFiveRemainderTwoPaidWindowReturn

end CollatzConjecture
