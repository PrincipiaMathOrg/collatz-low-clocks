import Collatz.Ledger.TriplingClockTwentyEightShallowMiddle

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private theorem clock25MiddleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

def triplingClockTwentyFiveMiddleOffset : ℕ → ℕ
  | 11 => 5 | 12 => 5 | 13 => 2 | 14 => 8 | 15 => 401
  | 16 => 32 | 17 => 32 | 18 => 68 | 19 => 374 | 20 => 35393 | 21 => 15710 | _ => 0

def triplingClockTwentyFiveMiddleExcess (D : ℕ) : ℕ := if D = 14 then 1 else 0

def triplingClockTwentyFiveMiddleDenominatorExponent : ℕ → ℕ
  | 11 => 2 | 12 => 2 | 13 => 1 | 15 => 7 | 16 => 2 | 17 => 2 | 18 => 2
  | 19 => 3 | 20 => 10 | 21 => 9 | _ => 0

private theorem clock25MiddleReference : ∀ D : Fin 22, 11 ≤ D.val →
    triplingClockTwentyFiveMiddleDenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 25 (triplingClockTwentyFiveMiddleDenominatorExponent D.val)
        (triplingClockTwentyFiveMiddleExcess D.val) (triplingClockTwentyFiveMiddleOffset D.val) 1 := by decide

theorem triplingClockTwentyFiveShallowMiddleLanding {D u v : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 21)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) :
    shortcutStep^[25] u =
      (triplingClockTwentyFiveMiddleOffset D + 3 ^ triplingClockTwentyFiveMiddleExcess D * v) /
        3 ^ triplingClockTwentyFiveMiddleDenominatorExponent D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (25 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock25MiddleReference ⟨D, by omega⟩ hlo
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock25MiddleCoefficient : ∀ D : Fin 22, 11 ≤ D.val →
    3 ^ D.val * 8 ≤ 2 ^ (D.val - 3 + 25) := by decide

private theorem clock25MiddleBudget {d D u v : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 21)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) :
    8 * v ≤ 2 ^ d * u := by
  have hcoeff := (clock25MiddleCoefficient ⟨D, by omega⟩ hlo).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 25 ≤ d + 25))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 25) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock25MiddleDirect {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v r s c C Q : ℕ} {path : List EarlySignedStep} {finish : ℕ × ℕ}
    (hQ : 0 < Q) (hd : Q ∣ c * s)
    (hchecked : earlySignedCheck ⟨8 * r, 8 * s⟩ (triplingDividedCofactorArm r s c C Q)
      0 finish (triplingDividedCofactorArm r s 1 0 1) path = true)
    (hr : v % s = r) (hprice : 8 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((c * v + C) / Q) := by
  simpa only [one_mul, add_zero, Nat.div_one] using
    triplingAgreement_of_dividedAffineCofactorPath hp hW (price := 8) (r := r) (s := s)
      (a := 1) (A := 0) (q := 1) (c := c) (C := C) (Q := Q)
      (by decide) hQ (by simp) hd hchecked hr hprice hbelow

private def clock25MiddleFirst : EarlySignedStep := ⟨13538916, 15, 0, 2, true, 1, 15, false⟩

private theorem clock25MiddleD11Checked :
    earlySignedCheck ⟨8 * 200803, 8 * 354294⟩ (triplingDividedCofactorArm 200803 354294 1 5 9)
      0 (15, 1) (triplingDividedCofactorArm 200803 354294 1 0 1)
      [clock25MiddleFirst] = true := by decide

private theorem clock25MiddleD13Checked :
    earlySignedCheck ⟨8 * 200803, 8 * 354294⟩ (triplingDividedCofactorArm 200803 354294 1 2 3)
      0 (10, 1) (triplingDividedCofactorArm 200803 354294 1 0 1)
      [⟨423091, 10, 0, 0, true, 1, 10, false⟩] = true := by decide

private theorem clock25MiddleD14Checked :
    earlySignedCheck ⟨8 * 200803, 8 * 354294⟩ (triplingDividedCofactorArm 200803 354294 3 8 1)
      0 (15, 1) (triplingDividedCofactorArm 200803 354294 1 0 1)
      [clock25MiddleFirst, ⟨13539078, 15, 0, 2, false, 15, 15, false⟩] = true := by decide

private def clock25MiddlePrefixArm (r s : ℕ) : EarlySignedAffine :=
  triplingDividedCofactorArm r s 32768 35464 177147

private theorem clock25MiddlePrefixChecked :
    earlySignedCheck ⟨8 * 200803, 8 * 28697814⟩ (clock25MiddlePrefixArm 200803 28697814)
      0 (0, 0) (triplingDividedCofactorArm 200803 28697814 1 0 1)
      [⟨1337176, 18, 0, 0, true, 1, 18, false⟩,
       ⟨334296, 16, 0, 2, true, 18, 16, false⟩] = true := by decide

/-- The two reverse comparisons used in phases 15 and 19 through 21
already agree on the weaker forced ternary progression of phase 15. -/
theorem triplingAgreement_of_clockTwentyFiveMiddlePrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 28697814 = 200803) (hprice : 8 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P ((32768 * v + 35464) / 177147) :=
  clock25MiddleDirect hp hW (c := 32768) (C := 35464) (Q := 177147)
    (by decide) (by decide) clock25MiddlePrefixChecked hr hprice hbelow

private theorem clock25MiddleAfterPrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v r s c C Q : ℕ} {path : List EarlySignedStep} {finish : ℕ × ℕ}
    (hQ : 0 < Q) (hd : Q ∣ c * s) (hstart : 177147 ∣ 32768 * s)
    (hchecked : earlySignedCheck ⟨8 * r, 8 * s⟩ (triplingDividedCofactorArm r s c C Q)
      0 finish (clock25MiddlePrefixArm r s) path = true)
    (hprefix : v % 28697814 = 200803) (hr : v % s = r)
    (hprice : 8 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((c * v + C) / Q) :=
  (triplingAgreement_of_clockTwentyFiveMiddlePrefix hp hW hprefix hprice hbelow).trans
    (triplingAgreement_of_dividedAffineCofactorPath hp hW (price := 8) (r := r) (s := s)
      (a := 32768) (A := 35464) (q := 177147) (c := c) (C := C) (Q := Q)
      (by decide) hQ hstart hd hchecked hr hprice hbelow)

private theorem clock25MiddleD15Checked :
    earlySignedCheck ⟨8 * 200803, 8 * 28697814⟩ (triplingDividedCofactorArm 200803 28697814 1 401 2187)
      0 (16, 1) (clock25MiddlePrefixArm 200803 28697814) [] = true := by decide

private theorem clock25MiddleD16Checked :
    earlySignedCheck ⟨8 * 28898617, 8 * 86093442⟩ (triplingDividedCofactorArm 28898617 86093442 1 32 9)
      0 (10, 1) (triplingDividedCofactorArm 28898617 86093442 1 0 1)
      [⟨128293435, 19, 0, 0, true, 1, 19, false⟩,
       ⟨2255158, 10, 2, 0, true, 19, 10, false⟩] = true := by decide

private theorem clock25MiddleD18Checked :
    earlySignedCheck ⟨8 * 28898617, 8 * 86093442⟩ (triplingDividedCofactorArm 28898617 86093442 1 68 9)
      0 (17, 1) (triplingDividedCofactorArm 28898617 86093442 1 0 1)
      [⟨60889267, 10, 5, 0, true, 1, 10, false⟩,
       ⟨54123796, 13, 3, 0, true, 10, 13, false⟩,
       ⟨32073384, 17, 0, 1, true, 13, 17, false⟩] = true := by decide

private theorem clock25MiddleD19Checked :
    earlySignedCheck ⟨8 * 803739595, 8 * 2324522934⟩
      (triplingDividedCofactorArm 803739595 2324522934 1 374 27)
      0 (12, 1) (clock25MiddlePrefixArm 803739595 2324522934)
      [⟨9292051, 12, 2, 0, true, 16, 12, false⟩] = true := by decide

private theorem clock25MiddleD20Checked :
    earlySignedCheck ⟨8 * 803739595, 8 * 2324522934⟩
      (triplingDividedCofactorArm 803739595 2324522934 1 35393 59049)
      0 (11, 1) (clock25MiddlePrefixArm 803739595 2324522934)
      [⟨16519170, 16, 0, 1, false, 16, 16, false⟩,
       ⟨516222, 11, 0, 2, true, 16, 11, false⟩] = true := by decide

private theorem clock25MiddleD21Checked :
    earlySignedCheck ⟨8 * 803739595, 8 * 2324522934⟩
      (triplingDividedCofactorArm 803739595 2324522934 1 15710 19683)
      0 (12, 1) (clock25MiddlePrefixArm 803739595 2324522934)
      [⟨2064898, 13, 0, 0, true, 16, 13, false⟩,
       ⟨1032454, 12, 0, 0, true, 13, 12, false⟩] = true := by decide

private theorem clock25MiddleComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b D u v : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 21) (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v)
    (hv : Odd v) (hprice : 8 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((triplingClockTwentyFiveMiddleOffset D + 3 ^ triplingClockTwentyFiveMiddleExcess D * v) /
      3 ^ triplingClockTwentyFiveMiddleDenominatorExponent D) := by
  have h11 : v % 354294 = 200803 :=
    triplingUpperCofactorResidue (m := 11) (r := 200803) hlo (by decide) hshape hv (by decide)
  have h15 (hd : 15 ≤ D) : v % 28697814 = 200803 :=
    triplingUpperCofactorResidue (m := 15) (r := 200803) hd (by decide) hshape hv (by decide)
  have h16 (hd : 16 ≤ D) : v % 86093442 = 28898617 :=
    triplingUpperCofactorResidue (m := 16) (r := 28898617) hd (by decide) hshape hv (by decide)
  have h19 (hd : 19 ≤ D) : v % 2324522934 = 803739595 :=
    triplingUpperCofactorResidue (m := 19) (r := 803739595) hd (by decide) hshape hv (by decide)
  have hA : P v ↔ P ((v + 5) / 9) := by
    simpa only [one_mul] using clock25MiddleDirect hp hW (c := 1) (C := 5) (Q := 9)
      (by decide) (by decide) clock25MiddleD11Checked h11 hprice hbelow
  have hB : P v ↔ P ((v + 2) / 3) := by
    simpa only [one_mul] using clock25MiddleDirect hp hW (c := 1) (C := 2) (Q := 3)
      (by decide) (by decide) clock25MiddleD13Checked h11 hprice hbelow
  have hC : P v ↔ P (3 * v + 8) := by
    simpa only [Nat.div_one] using clock25MiddleDirect hp hW (c := 3) (C := 8) (Q := 1)
      (by decide) (by decide) clock25MiddleD14Checked h11 hprice hbelow
  have hD (hd : 15 ≤ D) : P v ↔ P ((v + 401) / 2187) := by
    simpa only [one_mul] using clock25MiddleAfterPrefix hp hW (c := 1) (C := 401) (Q := 2187)
      (by decide) (by decide) (by decide) clock25MiddleD15Checked (h15 hd) (h15 hd) hprice hbelow
  have hE (hd : 16 ≤ D) : P v ↔ P ((v + 32) / 9) := by
    simpa only [one_mul] using clock25MiddleDirect hp hW (c := 1) (C := 32) (Q := 9)
      (by decide) (by decide) clock25MiddleD16Checked (h16 hd) hprice hbelow
  have hF (hd : 16 ≤ D) : P v ↔ P ((v + 68) / 9) := by
    simpa only [one_mul] using clock25MiddleDirect hp hW (c := 1) (C := 68) (Q := 9)
      (by decide) (by decide) clock25MiddleD18Checked (h16 hd) hprice hbelow
  have hG (hd : 19 ≤ D) : P v ↔ P ((v + 374) / 27) := by
    simpa only [one_mul] using clock25MiddleAfterPrefix hp hW (c := 1) (C := 374) (Q := 27)
      (by decide) (by decide) (by decide) clock25MiddleD19Checked (h15 (by omega)) (h19 hd) hprice hbelow
  have hH (hd : 19 ≤ D) : P v ↔ P ((v + 35393) / 59049) := by
    simpa only [one_mul] using clock25MiddleAfterPrefix hp hW (c := 1) (C := 35393) (Q := 59049)
      (by decide) (by decide) (by decide) clock25MiddleD20Checked (h15 (by omega)) (h19 hd) hprice hbelow
  have hI (hd : 19 ≤ D) : P v ↔ P ((v + 15710) / 19683) := by
    simpa only [one_mul] using clock25MiddleAfterPrefix hp hW (c := 1) (C := 15710) (Q := 19683)
      (by decide) (by decide) (by decide) clock25MiddleD21Checked (h15 (by omega)) (h19 hd) hprice hbelow
  interval_cases D <;>
    norm_num [triplingClockTwentyFiveMiddleOffset, triplingClockTwentyFiveMiddleExcess,
      triplingClockTwentyFiveMiddleDenominatorExponent]
  all_goals first
    | simpa only [add_comm] using hA
    | simpa only [add_comm] using hB
    | simpa only [add_comm] using hC
    | simpa only [add_comm] using hD (by decide)
    | simpa only [add_comm] using hE (by decide)
    | simpa only [add_comm] using hF (by decide)
    | simpa only [add_comm] using hG (by decide)
    | simpa only [add_comm] using hH (by decide)
    | simpa only [add_comm] using hI (by decide)

/-- Each shallow middle phase at clock 25 has a uniform return at the
existing rank, with strict helper prices on the entire cofactor progression. -/
theorem triplingAgreement_of_clockTwentyFiveShallowMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 11 ≤ D) (hDhi : D ≤ 21) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 25 * v by positivity)) hshape
  have hcmp := clock25MiddleComparison hp hW hDlo hDhi hshape hv
    (clock25MiddleBudget hDlo hDhi hphase hshape) hbelow
  have hl := (clock25MiddleLabel hp (shortcutFork_halvings d u)).trans
    (clock25MiddleLabel hp (triplingClockTwentyFiveShallowMiddleLanding hDlo hDhi hshape))
  exact hl.trans (hcmp.symm.trans (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 25) hphase hshape).symm)

#print axioms triplingClockTwentyFiveShallowMiddleLanding
#print axioms triplingAgreement_of_clockTwentyFiveMiddlePrefix
#print axioms triplingAgreement_of_clockTwentyFiveShallowMiddle

end CollatzConjecture
