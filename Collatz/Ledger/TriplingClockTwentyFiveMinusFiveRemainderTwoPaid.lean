import Collatz.Ledger.TriplingClockThirtyFiveDeep
import Collatz.Ledger.TriplingClockTwentyFiveMinusFiveRemainderTwoReturn

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1300000

private theorem clock25MinusFivePaidFold_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y clock : ℕ}
    (he : shortcutStep^[clock] x = y) : P x ↔ P y := by
  subst y
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- An adjacent negative-phase contact and the checked return on the ternary-one
class compare the odd adjacent pair through its smaller even label. -/
theorem triplingAdjacentOdd_of_ternaryOnePaidFoldWith
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {b C s t : ℕ} (ht : 0 < t)
    (hC : C = 2 ^ s * t)
    (hjoin : P (3 ^ s * (9 * t) - 1) ↔ P (3 * (3 ^ s * (9 * t)) - 1))
    (hres : (2 * C) % 4782969 = 1) (hbudget : 214 * (2 * C) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (4 * C - 1) ↔ P (4 * C) := by
  have hCpos : 0 < C := hC.symm ▸ (by positivity : 0 < 2 ^ s * t)
  have hpay := triplingTernaryOneReturn_of_parentBudget hp hW (by omega : 1 < 2 * C) hres hbudget hbelow
  have hlow := clock25MinusFivePaidFold_label hp (adaptive_odd_shift s (9 * t) (by positivity))
  have hhigh := clock25MinusFivePaidFold_label hp (adaptive_odd_shift (s + 1) (9 * t) (by positivity))
  rw [show 2 ^ s * (9 * t) = 9 * C by rw [hC]; ring] at hlow
  rw [show 2 ^ (s + 1) * (9 * t) = 9 * (2 * C) by rw [hC, pow_succ]; ring,
    show 3 ^ (s + 1) * (9 * t) = 3 * (3 ^ s * (9 * t)) by rw [pow_succ]; ring] at hhigh
  have hhalf : P (2 * C) ↔ P C := by
    simpa only [pow_one] using clock25MinusFivePaidFold_label hp (shortcutFork_halvings 1 C)
  have hl : P (4 * C - 1) ↔ P (9 * C - 1) := by
    simpa only [show (2 : ℕ) ^ 2 = 4 by decide, show (3 : ℕ) ^ 2 = 9 by decide] using
      clock25MinusFivePaidFold_label hp (adaptive_odd_shift 2 C hCpos)
  have hr : P (4 * C) ↔ P C := by
    simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using
      clock25MinusFivePaidFold_label hp (shortcutFork_halvings 2 C)
  exact hl.trans (hlow.trans (hjoin.trans (hhigh.symm.trans (hpay.symm.trans (hhalf.trans hr.symm)))))

theorem triplingAdjacentOdd_of_ternaryOnePaidFold
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {b C s t : ℕ} (ht : 0 < t)
    (hC : C = 2 ^ s * t) (hphase : (3 ^ s * t) % 4 = 3)
    (hres : (2 * C) % 4782969 = 1) (hbudget : 214 * (2 * C) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (4 * C - 1) ↔ P (4 * C) := by
  have hfree := adaptive_free_phase hp (x := 3 ^ s * (9 * t)) (by
    rw [show 3 ^ s * (9 * t) = 9 * (3 ^ s * t) by ring, Nat.mul_mod, hphase])
  exact triplingAdjacentOdd_of_ternaryOnePaidFoldWith hp hW ht hC hfree hres hbudget hbelow

private theorem clock25MinusFivePaidFold_power {q j cut price : ℕ}
    (hq : Odd q) (hcut : q / 2 + cut ≤ j)
    (hconstant : price * 3 ^ (cut + 4) ≤ 3 * 2 ^ (2 * cut + 5)) :
    price * 3 ^ j * 3 ^ (2 * q + 2) ≤ 4 ^ j * (3 * 2 ^ (3 * q + 2)) := by
  let r := q / 2
  let k := j - (r + cut)
  have hq' : q = 2 * r + 1 := by
    dsimp only [r]
    have hmod := Nat.odd_iff.mp hq
    omega
  have hj' : j = r + cut + k := by dsimp only [k, r]; omega
  have hL : j + (2 * q + 2) = 5 * r + (cut + 4) + k := by omega
  have hR : 2 * j + (3 * q + 2) = 8 * r + (2 * cut + 5) + 2 * k := by omega
  have hr : (3 : ℕ) ^ (5 * r) ≤ 2 ^ (8 * r) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hk : (3 : ℕ) ^ k ≤ 2 ^ (2 * k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hfour : (2 : ℕ) ^ (2 * j) = 4 ^ j := by rw [pow_mul]; rfl
  calc
    _ = (price * 3 ^ (cut + 4)) * 3 ^ (5 * r) * 3 ^ k := by
      rw [mul_assoc, ← pow_add, hL, pow_add, pow_add]
      ring
    _ ≤ (3 * 2 ^ (2 * cut + 5)) * 2 ^ (8 * r) * 2 ^ (2 * k) :=
      Nat.mul_le_mul (Nat.mul_le_mul hconstant hr) hk
    _ = 3 * 2 ^ (8 * r + (2 * cut + 5) + 2 * k) := by rw [pow_add, pow_add]; ring
    _ = _ := by rw [← hR, pow_add, hfour]; ring

/-- The exact coefficient test makes the folded helper affordable on the raw
profile. The factor raised to half the period count is `243 / 256`. -/
theorem triplingClockTwentyFiveMinusFive_paidFoldBudget
    {N b q a j A C cut price : ℕ} (hN : N = 3 ^ (2 * q + 2) * a) (hbin : N % 256 = 5)
    (hq : Odd q) (hcut : q / 2 + cut ≤ j)
    (hconstant : price * 3 ^ (cut + 4) ≤ 3 * 2 ^ (2 * cut + 5)) (hA : 0 < A)
    (hshape : 4 + 243 * (N / 256) = 1 + 4 ^ j * (2 * A))
    (hterminal : 3 ^ j * A + 1 = 2 * C) (hraw : 3 * (2 ^ (3 * q + 2) * a) ≤ b) :
    price * (2 * C) ≤ b := by
  have hrepr := Nat.mod_add_div N 256
  rw [hbin] at hrepr
  have hsize : 4 ^ j * (2 * A) ≤ N := by clear * - hrepr hshape; omega
  have hApos : 0 < 3 ^ j * A := by positivity
  have hC : 2 * C ≤ 3 ^ j * (2 * A) := by
    rw [← hterminal, show 3 ^ j * (2 * A) = 2 * (3 ^ j * A) by ring]
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (4 : ℕ) ^ j)
  calc
    _ = price * (4 ^ j * (2 * C)) := by ring
    _ ≤ price * (4 ^ j * (3 ^ j * (2 * A))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hC)
    _ = price * (3 ^ j * (4 ^ j * (2 * A))) := by ring
    _ ≤ price * (3 ^ j * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsize)
    _ = (price * 3 ^ j * 3 ^ (2 * q + 2)) * a := by rw [hN]; ring
    _ ≤ (4 ^ j * (3 * 2 ^ (3 * q + 2))) * a :=
      Nat.mul_le_mul_right a (clock25MinusFivePaidFold_power hq hcut hconstant)
    _ ≤ 4 ^ j * b := by
      rw [mul_assoc, mul_assoc]
      exact Nat.mul_le_mul_left _ hraw

def TriplingClockTwentyFiveMinusFiveRemainderTwoPaid (N q : ℕ) : Prop :=
  N % 256 = 5 ∧ ∃ j A s t : ℕ, q / 2 + 19 ≤ j ∧ 0 < A ∧ 0 < t ∧
    4 + 243 * (N / 256) = 1 + 4 ^ j * (2 * A) ∧
    3 ^ j * A + 1 = 2 * (2 ^ s * t) ∧ (3 ^ s * t) % 4 = 3

theorem triplingClockTwentyFiveMinusFive_ternaryOneOfPaidFold
    {j A C : ℕ} (hj : 14 ≤ j) (hterminal : 3 ^ j * A + 1 = 2 * C) : (2 * C) % 4782969 = 1 := by
  have hdiv : (4782969 : ℕ) ∣ 3 ^ j := pow_dvd_pow 3 hj
  rw [← hterminal, Nat.add_mod, Nat.mod_eq_zero_of_dvd (hdiv.trans (dvd_mul_right _ _)), zero_add]

theorem triplingClockTwentyFiveMinusFive_remainderTwoDonorOfFoldedPair {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {N j A C : ℕ} (hb : N % 256 = 5) (hA : 0 < A)
    (hshape : 4 + 243 * (N / 256) = 1 + 4 ^ j * (2 * A))
    (hterminal : 3 ^ j * A + 1 = 2 * C) (hpair : P (4 * C - 1) ↔ P (4 * C)) :
    P (4 * N - 5) ↔ P (3 * N - 1) := by
  have heL : 1 + 3 ^ j * (2 * A) = 4 * C - 1 := by
    rw [show 3 ^ j * (2 * A) = 2 * (3 ^ j * A) by ring]
    clear * - hterminal
    omega
  have heR : 2 + 3 ^ j * (2 * A) = 4 * C := by
    rw [show 3 ^ j * (2 * A) = 2 * (3 ^ j * A) by ring]
    clear * - hterminal
    omega
  obtain ⟨hLFold, hRFold⟩ := triplingAdjacentPositiveFoldLabels hp j (2 * A) (by positivity)
  rw [heL] at hLFold
  rw [heR] at hRFold
  obtain ⟨hL, hR⟩ := triplingClockTwentyFiveMinusFive_remainderTwoAdjacentIterates hb
  have hlabelL := clock25MinusFivePaidFold_label hp hL
  have hlabelR := clock25MinusFivePaidFold_label hp hR
  have hshape' : 5 + 243 * (N / 256) = 2 + 4 ^ j * (2 * A) := by clear * - hshape; omega
  rw [hshape] at hlabelL
  rw [hshape'] at hlabelR
  exact hlabelL.trans (hLFold.trans (hpair.trans (hRFold.symm.trans hlabelR.symm)))

theorem triplingClockTwentyFiveMinusFive_remainderTwoDonorOfPaid
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {b q a : ℕ} (hq : Odd q)
    (hguard : TriplingClockTwentyFiveMinusFiveRemainderTwoPaid (3 ^ (2 * q + 2) * a) q)
    (hraw : 3 * (2 ^ (3 * q + 2) * a) ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (4 * (3 ^ (2 * q + 2) * a) - 5) ↔ P (3 * (3 ^ (2 * q + 2) * a) - 1) := by
  let N := 3 ^ (2 * q + 2) * a
  change TriplingClockTwentyFiveMinusFiveRemainderTwoPaid N q at hguard
  obtain ⟨hb, j, A, s, t, hj, hA, ht, hshape, hterminal, hphase⟩ := hguard
  let C := 2 ^ s * t
  change 3 ^ j * A + 1 = 2 * C at hterminal
  have hres := triplingClockTwentyFiveMinusFive_ternaryOneOfPaidFold (by omega : 14 ≤ j) hterminal
  have hbudget := triplingClockTwentyFiveMinusFive_paidFoldBudget (price := 214) (cut := 19)
    (rfl : N = 3 ^ (2 * q + 2) * a) hb hq hj (by decide) hA hshape hterminal hraw
  have hpair := triplingAdjacentOdd_of_ternaryOnePaidFold hp hW ht (rfl : C = 2 ^ s * t)
    hphase hres hbudget hbelow
  exact triplingClockTwentyFiveMinusFive_remainderTwoDonorOfFoldedPair hp hb hA hshape hterminal hpair

theorem triplingAgreement_of_clockTwentyFiveMinusFiveRemainderTwoPaidReturn
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W) {d D u v H q a : ℕ}
    (hd : 19 ≤ d) (hDlo : 25 ≤ D) (hDhi : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hH : 39 ≤ H) (hodd : Odd H) (hperiod : H = 3 * q + 2) (ha : 0 < a)
    (hfac : v + 5 = 9 * (2 ^ H * a))
    (hguard : TriplingClockTwentyFiveMinusFiveRemainderTwoPaid (3 ^ (2 * q + 2) * a) q)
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
    (triplingClockTwentyFiveMinusFive_remainderTwoDonorOfPaid hp hW hq hguard hraw hbelow) hbudget hbelow

#print axioms triplingAdjacentOdd_of_ternaryOnePaidFoldWith
#print axioms triplingAdjacentOdd_of_ternaryOnePaidFold
#print axioms triplingClockTwentyFiveMinusFive_paidFoldBudget
#print axioms triplingClockTwentyFiveMinusFive_ternaryOneOfPaidFold
#print axioms triplingClockTwentyFiveMinusFive_remainderTwoDonorOfFoldedPair
#print axioms triplingClockTwentyFiveMinusFive_remainderTwoDonorOfPaid
#print axioms triplingAgreement_of_clockTwentyFiveMinusFiveRemainderTwoPaidReturn

end CollatzConjecture
