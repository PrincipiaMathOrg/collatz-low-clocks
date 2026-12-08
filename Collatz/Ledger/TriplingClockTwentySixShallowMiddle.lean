import Collatz.Ledger.TriplingClockTwentyEightShallowMiddle
import Collatz.Ledger.TriplingClockTwentySixDeep

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 850000

private theorem clock26MiddleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private def clock26MiddleOffset (D : ℕ) : ℕ :=
  if D = 15 then 565 else if D = 13 then 1 else 4

private def clock26MiddleExcess (D : ℕ) : ℕ :=
  if D = 14 then 1 else 0

private def clock26MiddleDenominator (D : ℕ) : ℕ :=
  if D = 15 then 6 else if D = 14 then 0 else 1

private theorem clock26MiddleReference : ∀ D : Fin 16, 11 ≤ D.val →
    clock26MiddleDenominator D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 26 (clock26MiddleDenominator D.val)
        (clock26MiddleExcess D.val) (clock26MiddleOffset D.val) 1 := by decide

theorem triplingClockTwentySixShallowMiddleLanding {D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 15)
    (hshape : 3 ^ D * u = 1 + 2 ^ 26 * v) :
    shortcutStep^[26] u = (clock26MiddleOffset D + 3 ^ clock26MiddleExcess D * v) /
      3 ^ clock26MiddleDenominator D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (26 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock26MiddleReference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock26MiddleCoefficient : ∀ D : Fin 16, 11 ≤ D.val →
    3 ^ D.val * 8 ≤ 2 ^ (D.val - 3 + 26) := by decide

private theorem clock26MiddlePrice {d D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 15)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 26 * v) :
    8 * v ≤ 2 ^ d * u := by
  have hcoeff := (clock26MiddleCoefficient ⟨D, by omega⟩ hmin).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 26 ≤ d + 26))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 26) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock26MiddleD11Checked :
    earlySignedCheck ⟨8 * 188975, 8 * 354294⟩ (triplingDividedCofactorArm 188975 354294 1 4 3)
      0 (7, 1) (triplingDividedCofactorArm 188975 354294 1 0 1)
      [⟨49771, 7, 0, 0, true, 1, 7, false⟩] = true := by decide

private theorem clock26MiddleD13Checked :
    earlySignedCheck ⟨8 * 897563, 8 * 3188646⟩ (triplingDividedCofactorArm 897563 3188646 1 1 3)
      0 (14, 1) (triplingDividedCofactorArm 897563 3188646 1 0 1)
      [⟨236395, 7, 2, 0, true, 1, 7, false⟩,
       ⟨118198, 6, 2, 0, true, 7, 6, false⟩,
       ⟨3362068, 14, 0, 0, false, 6, 14, false⟩] = true := by decide

private theorem clock26MiddleD15Checked :
    earlySignedCheck ⟨8 * 7274855, 8 * 28697814⟩ (triplingDividedCofactorArm 7274855 28697814 1 565 729)
      0 (9, 1) (triplingDividedCofactorArm 7274855 28697814 1 0 1)
      [⟨1916011, 7, 4, 0, true, 1, 7, false⟩,
       ⟨958006, 6, 4, 0, true, 7, 6, false⟩,
       ⟨94618, 9, 0, 0, true, 6, 9, false⟩] = true := by decide

private theorem clock26MiddleComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b D u v : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 15) (hshape : 3 ^ D * u = 1 + 2 ^ 26 * v)
    (hv : Odd v) (hprice : 8 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((clock26MiddleOffset D + 3 ^ clock26MiddleExcess D * v) / 3 ^ clock26MiddleDenominator D) := by
  have h11 : P v ↔ P ((v + 4) / 3) := by
    have hr : v % 354294 = 188975 :=
      triplingUpperCofactorResidue (m := 11) (r := 188975) hlo (by decide) hshape hv (by decide)
    simpa only [one_mul, add_zero, Nat.div_one] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (price := 8) (r := 188975) (s := 354294)
        (a := 1) (A := 0) (q := 1) (c := 1) (C := 4) (Q := 3)
        (by decide) (by decide) (by decide) (by decide) clock26MiddleD11Checked hr hprice hbelow
  have h13 (hD : 13 ≤ D) : P v ↔ P ((v + 1) / 3) := by
    have hr : v % 3188646 = 897563 :=
      triplingUpperCofactorResidue (m := 13) (r := 897563) hD (by decide) hshape hv (by decide)
    simpa only [one_mul, add_zero, Nat.div_one] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (price := 8) (r := 897563) (s := 3188646)
        (a := 1) (A := 0) (q := 1) (c := 1) (C := 1) (Q := 3)
        (by decide) (by decide) (by decide) (by decide) clock26MiddleD13Checked hr hprice hbelow
  have h14 (hD : 14 ≤ D) : P v ↔ P (3 * v + 4) := by
    have hr : v % 9565938 = 7274855 :=
      triplingUpperCofactorResidue (m := 14) (r := 7274855) hD (by decide) hshape hv (by decide)
    exact (triplingAgreement_of_clockTwentySixDeepCofactor hp hW hr (by omega) hbelow).symm
  have h15 (hD : 15 ≤ D) : P v ↔ P ((v + 565) / 729) := by
    have hr : v % 28697814 = 7274855 :=
      triplingUpperCofactorResidue (m := 15) (r := 7274855) hD (by decide) hshape hv (by decide)
    simpa only [one_mul, add_zero, Nat.div_one] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (price := 8) (r := 7274855) (s := 28697814)
        (a := 1) (A := 0) (q := 1) (c := 1) (C := 565) (Q := 729)
        (by decide) (by decide) (by decide) (by decide) clock26MiddleD15Checked hr hprice hbelow
  interval_cases D <;> norm_num [clock26MiddleOffset, clock26MiddleExcess, clock26MiddleDenominator]
  all_goals first
    | simpa only [add_comm] using h11
    | simpa only [add_comm] using h13 (by decide)
    | simpa only [add_comm] using h14 (by decide)
    | simpa only [add_comm] using h15 (by decide)

/-- Every shallow middle profile at clock 26 has a strictly priced
return on its full forced cofactor progression. -/
theorem triplingAgreement_of_clockTwentySixShallowMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 11 ≤ D) (hDhi : D ≤ 15) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 26 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 26 * v by positivity)) hshape
  have hcmp := clock26MiddleComparison hp hW hDlo hDhi hshape hv
    (clock26MiddlePrice hDlo hDhi hphase hshape) hbelow
  have hl := (clock26MiddleLabel hp (shortcutFork_halvings d u)).trans
    (clock26MiddleLabel hp (triplingClockTwentySixShallowMiddleLanding hDlo hDhi hshape))
  exact hl.trans (hcmp.symm.trans (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 26) hphase hshape).symm)

#print axioms triplingClockTwentySixShallowMiddleLanding
#print axioms triplingAgreement_of_clockTwentySixShallowMiddle

end CollatzConjecture
