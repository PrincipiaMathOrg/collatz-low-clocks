import Collatz.Ledger.TriplingMiddleClockSeventySix

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private theorem middleClock75EarlierThresholds : ∀ D : Fin 35, ∀ phase : Bool, 5 ≤ D.val →
    triplingUpperEvenHelperThreshold (D.val - 3 + phase.toNat) D.val ≤ 74 := by decide

/-- Every middle phase below 35 already has an exclusive cutoff at most 74. -/
theorem triplingUpperEvenHelperThreshold_le74_of_phase_le34 {d D : ℕ}
    (hD : 5 ≤ D) (hmax : D ≤ 34) (hphase : D = d + 2 ∨ D = d + 3) :
    triplingUpperEvenHelperThreshold d D ≤ 74 := by
  rcases hphase with h | h
  · have hd : D - 3 + true.toNat = d := by simp; omega
    simpa only [hd] using middleClock75EarlierThresholds ⟨D, by omega⟩ true hD
  · have hd : D - 3 + false.toNat = d := by simp; omega
    simpa only [hd] using middleClock75EarlierThresholds ⟨D, by omega⟩ false hD

private theorem middleClock75Phase_of_path {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v seed stride index unitPrice anchor : ℕ} {finish : ℕ × ℕ} {path : List EarlySignedStep}
    (hpath : earlySignedCheck ⟨unitPrice * seed, unitPrice * stride⟩ ⟨seed, stride⟩ anchor
      finish ⟨3 * seed, 3 * stride⟩ path = true)
    (hv : v = seed + stride * index) (hprice : unitPrice * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 * v) ↔ P v := by
  have hcost : (⟨unitPrice * seed, unitPrice * stride⟩ : EarlySignedAffine).value index ≤ b := by
    rw [EarlySignedAffine.value, mul_assoc, ← mul_add, ← hv]
    exact hprice
  rw [show 3 * v = 3 * seed + (3 * stride) * index by rw [hv]; ring, hv]
  exact earlySignedCheck_sound hp hW hpath index hcost hbelow

/-- The anchor is `(9 * v - 1) / 2 = 652 + 729 * k` when `v = 145 + 162 * k`. -/
private def middleClockSeventyFivePath : List EarlySignedStep := [
  ⟨110, 8, 0, 4, false, 1, 8, true⟩,
  ⟨139, 9, 0, 4, false, 8, 9, true⟩,
  ⟨502, 11, 0, 3, false, 9, 11, true⟩,
  ⟨8, 5, 0, 0, true, 11, 5, true⟩,
  ⟨1009, 13, 0, 4, true, 5, 13, true⟩,
  ⟨38, 8, 0, 2, true, 13, 8, true⟩,
  ⟨197, 10, 0, 4, true, 8, 10, true⟩
]

private theorem middleClockSeventyFivePath_checked :
    earlySignedCheck ⟨2 ^ 29 * 145, 2 ^ 29 * 162⟩ ⟨145, 162⟩ 652
      (10, 1) ⟨3 * 145, 3 * 162⟩ middleClockSeventyFivePath = true := by decide

/-- A compact pure positive return at the forced ternary precision of the
middle clock-75 profiles. -/
theorem triplingMiddleClock75_purePhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hmod : v % 81 = 64) (hv : Odd v) (hprice : 2 ^ 29 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 * v) ↔ P v := by
  have hq := Nat.mod_add_div v 81
  have ho := Nat.odd_iff.mp hv
  have hv' : v = 145 + 162 * (v / 162) := by omega
  exact middleClock75Phase_of_path hp hW middleClockSeventyFivePath_checked hv' hprice hbelow

/-- The wider residue uses the anchor `(81 * v - 1) / 2 = 40 + 729 * k`
when `v = 1 + 18 * k`. -/
private def middleClockSeventyFiveWidePath : List EarlySignedStep := [
  ⟨640, 7, 0, 2, false, 1, 7, true⟩,
  ⟨81686, 14, 0, 3, false, 7, 14, true⟩,
  ⟨40492, 13, 0, 3, false, 14, 13, true⟩,
  ⟨20138, 12, 0, 3, true, 13, 12, true⟩,
  ⟨5048, 10, 0, 4, true, 12, 10, true⟩,
  ⟨11473, 11, 0, 4, true, 10, 11, true⟩,
  ⟨5777, 10, 0, 4, true, 11, 10, true⟩,
  ⟨1505, 8, 0, 4, true, 10, 8, true⟩,
  ⟨437, 6, 0, 4, true, 8, 6, true⟩,
  ⟨5548, 9, 0, 3, false, 6, 9, true⟩,
  ⟨1369, 7, 0, 2, false, 9, 7, true⟩,
  ⟨2729, 8, 0, 2, false, 7, 8, true⟩,
  ⟨170, 4, 0, 4, true, 8, 4, true⟩
]

private theorem middleClockSeventyFiveWidePath_checked :
    earlySignedCheck ⟨2 ^ 35, 2 ^ 35 * 18⟩ ⟨1, 18⟩ 40
      (4, 1) ⟨3, 54⟩ middleClockSeventyFiveWidePath = true := by decide

/-- With the stated budget, tripling preserves the label on every odd
base congruent to one modulo nine. -/
theorem triplingOddTripling_of_mod9OneWithBudget {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hmod : v % 9 = 1) (hv : Odd v) (hprice : 2 ^ 35 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 * v) ↔ P v := by
  have hq := Nat.mod_add_div v 9
  have ho := Nat.odd_iff.mp hv
  have hv' : v = 1 + 18 * (v / 18) := by omega
  exact middleClock75Phase_of_path hp hW middleClockSeventyFiveWidePath_checked hv' hprice hbelow

private theorem middleClock75_residue {D u v : ℕ} (hD : 4 ≤ D)
    (hshape : 3 ^ D * u = 1 + 2 ^ 75 * v) : v % 81 = 64 := by
  have hdiv : (81 : ℕ) ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hmod : Nat.ModEq 81 (1 + 2 ^ 75 * v) (1 + 2 ^ 75 * 64) := by
    change (1 + 2 ^ 75 * v) % 81 = (1 + 2 ^ 75 * 64) % 81
    rw [← hshape, Nat.mod_eq_zero_of_dvd hdiv]
    decide
  exact (Nat.ModEq.add_left_cancel' 1 hmod).cancel_left_of_coprime
    ((by decide : Nat.Coprime 81 2).pow_right 75)

private theorem middleClock75_price {d D u v : ℕ} (hmax : D ≤ 40)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 75 * v) :
    2 ^ 29 * v ≤ 2 ^ d * u := by
  have hpow : 3 ^ D ≤ (2 : ℕ) ^ (2 * D) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hcoeff : 3 ^ D * 2 ^ 29 ≤ 2 ^ (d + 75) := by
    have hn : 2 * D + 29 ≤ d + 75 := by omega
    calc
      _ ≤ (2 : ℕ) ^ (2 * D) * 2 ^ 29 := Nat.mul_le_mul_right _ hpow
      _ = 2 ^ (2 * D + 29) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (d + 75) := Nat.pow_le_pow_right (by decide) hn
  have hbase : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 75) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  calc
    _ = (3 ^ D * 2 ^ 29) * v := by ring
    _ ≤ 2 ^ (d + 75) * v := Nat.mul_le_mul_right v hcoeff
    _ ≤ 3 ^ D * (2 ^ d * u) := by rw [hbase]; exact Nat.le_add_left _ _

private theorem middleClock75_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a z clock : ℕ} (h : shortcutStep^[clock] a = z) : P a ↔ P z := by
  subst z
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The twelve middle profiles with effective cutoff 76 all return at
clock 75 through the same pure positive label. -/
theorem triplingAgreement_of_middleClockSeventyFive {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hD : 35 ≤ D) (hmax : D ≤ 40) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 75 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hprofile : Nonempty (TriplingUpperHalvingLanding D 75 2) := by
    have ht : triplingUpperHalvingClock D = 75 := by interval_cases D <;> decide
    have hE : triplingUpperHalvingExcess D = 2 := by interval_cases D <;> decide
    simpa only [ht, hE] using triplingUpperHalving_landing (by omega : 2 ≤ D) (by omega : D ≤ 42)
  obtain ⟨profile⟩ := hprofile
  have hland : shortcutStep^[75] u = 1 + 9 * v := by
    simpa only [pow_zero, one_mul, show (3 : ℕ) ^ 2 = 9 by decide] using
      triplingUpperHalving_lift (H := 0) profile hshape
  have hsib : shortcutStep (1 + 9 * v) = shortcutStep (3 * v) := by
    have he : Even (1 + 9 * v) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hv; omega)
    have ho : ¬ Even (3 * v) := Nat.not_even_iff_odd.mpr ((by decide : Odd 3).mul hv)
    simp only [shortcutStep, ite_eq_left he, ite_eq_right ho]
    omega
  have hparent := hp (1 + 9 * v)
  rw [hsib] at hparent
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hx
    rw [hx, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 75 * v by positivity)) hshape
  have hleft := (middleClock75_label hp (shortcutFork_halvings d u)).trans
    ((middleClock75_label hp hland).trans (hparent.trans (hp (3 * v)).symm))
  have hright := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 75) hphase hshape
  have hmiddle := triplingMiddleClock75_purePhase hp hW (middleClock75_residue (by omega) hshape)
    hv (middleClock75_price hmax hphase hshape) hbelow
  exact hleft.trans (hmiddle.trans hright.symm)

#print axioms triplingUpperEvenHelperThreshold_le74_of_phase_le34
#print axioms triplingMiddleClock75_purePhase
#print axioms triplingOddTripling_of_mod9OneWithBudget
#print axioms triplingAgreement_of_middleClockSeventyFive

end CollatzConjecture
