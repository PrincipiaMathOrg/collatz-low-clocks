import Collatz.Ledger.TriplingClockTwentyNineShallowMiddle
import Collatz.Ledger.TriplingClockTwentyNineDeep

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 650000

private theorem clock28MiddleLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The same upper zero return at six shortcuts also permits the
lower reference to stop at one third at clock eight. -/
theorem triplingAgreement_of_minusFortySevenAtEight {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b c v : ℕ} (hc : 243 * c + 47 = 256 * v)
    (hcMod : c % 9 = 1) (hprice : W c < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((1 + v) / 3) := by
  have hc' : (243 : ℤ) * (c : ℤ) + 47 = 256 * (v : ℤ) := by exact_mod_cast hc
  have hshape : (3 : ℤ) ^ (3 + 2 : ℕ) * (c : ℤ) = -47 + 2 ^ (8 + 0 : ℕ) * (v : ℤ) := by
    norm_num
    omega
  simpa only [pow_zero, pow_one, one_mul] using
    triplingAgreement_of_upperZeroRationalReference hp (t := 6) (k := 1) (E := 0) (A := 1)
      (by decide) (by decide) hshape (by decide) (by decide) (by omega) hcMod hprice hbelow

/-- The clock-28 residue makes the signed helper light on the whole
progression. Its raw cost is strictly less than twice the cofactor. -/
theorem triplingAgreement_of_clockTwentyEightPlusThird {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 39366 = 2957) (hbudget : 2 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P ((1 + v) / 3) := by
  let j := v / 39366
  let c := 3115 + 41472 * j
  have hv : v = 2957 + 39366 * j := by
    rw [← hr]
    exact (Nat.mod_add_div _ _).symm
  have hshape : 243 * c + 47 = 256 * v := by rw [hv]; dsimp only [c]; ring
  have hc9 : c % 9 = 1 := by dsimp only [c]; omega
  have h16 : c % 16 = 11 := by dsimp only [c]; omega
  have h81 : c % 81 = 37 := by dsimp only [c]; omega
  have avoid {m n R : ℕ} (hdvd : n ∣ m) (hne : c % n ≠ R % n) : c % m ≠ R := by
    intro he
    exact hne ((Nat.mod_mod_of_dvd c hdvd).symm.trans (congrArg (· % n) he))
  have avoid16 {m R : ℕ} (hdvd : 16 ∣ m) (hR : 11 ≠ R % 16) : c % m ≠ R :=
    avoid hdvd (by rw [h16]; exact hR)
  have avoid81 {m R : ℕ} (hdvd : 81 ∣ m) (hR : 37 ≠ R % 81) : c % m ≠ R :=
    avoid hdvd (by rw [h81]; exact hR)
  have hwBase : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, avoid16 (m := 8192) (R := 2031) (by decide) (by decide),
      avoid16 (m := 16) (R := 1) (by decide) (by decide),
      avoid81 (m := 4782969) (R := 1) (by decide) (by decide),
      avoid81 (m := 4782969) (R := 4782952) (by decide) (by decide),
      avoid16 (m := 1099511627776) (R := 1099511627759) (by decide) (by decide),
      avoid16 (m := 1099511627776) (R := 1099511627768) (by decide) (by decide),
      avoid16 (m := 1099511627776) (R := 1099511627775) (by decide) (by decide),
      avoid16 (m := 1099511627776) (R := 0) (by decide) (by decide), ite_false, one_mul]
  have hc4 : c % 4 ≠ 1 := by dsimp only [c]; omega
  have hw := hW.2.2 c hwBase (Or.inl hc4)
    (avoid16 (m := 262144) (R := 194543) (by decide) (by decide))
  have hcost : c < 2 * v := by rw [hv]; dsimp only [c]; omega
  exact triplingAgreement_of_minusFortySevenAtEight hp hshape hc9
    (hw.trans_lt (hcost.trans_le (hbudget.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))) hbelow

private theorem clock28D13Checked :
    earlySignedCheck ⟨2 ^ 4 * 2957, 2 ^ 4 * 4374⟩ (triplingDividedCofactorArm 2957 4374 3 2 1)
      0 (9, 1) (triplingDividedCofactorArm 2957 4374 1 0 1)
      [⟨5914, 2, 1, 0, false, 1, 2, false⟩,
       ⟨252324, 9, 0, 2, true, 2, 9, false⟩] = true := by decide

private theorem clock28D15Checked :
    earlySignedCheck ⟨2 ^ 4 * 1420133, 2 ^ 4 * 3188646⟩ (triplingDividedCofactorArm 1420133 3188646 1 202 243)
      0 (11, 1) (triplingDividedCofactorArm 1420133 3188646 1 0 1)
      [⟨3989620, 12, 1, 0, true, 1, 12, false⟩,
       ⟨664938, 11, 0, 2, true, 12, 11, false⟩] = true := by decide

private def clock28LowerOffset (D : ℕ) : ℕ :=
  if D = 13 then 2 else if D = 15 then 202 else 1

private def clock28LowerExcess (D : ℕ) : ℕ :=
  if D = 13 ∨ D = 14 then 1 else 0

private def clock28LowerDenominatorExponent (D : ℕ) : ℕ :=
  if D ≤ 12 then 1 else if D = 15 then 5 else 0

private theorem clock28Reference : ∀ D : Fin 16, 11 ≤ D.val →
    clock28LowerDenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 28 (clock28LowerDenominatorExponent D.val)
        (clock28LowerExcess D.val) (clock28LowerOffset D.val) 1 := by decide

theorem triplingClockTwentyEightShallowMiddleLanding {D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 15)
    (hshape : 3 ^ D * u = 1 + 2 ^ 28 * v) :
    shortcutStep^[28] u = (clock28LowerOffset D + 3 ^ clock28LowerExcess D * v) /
      3 ^ clock28LowerDenominatorExponent D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (28 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock28Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock28Budget : ∀ D : Fin 16, 11 ≤ D.val →
    3 ^ D.val * 2 ^ 4 ≤ 2 ^ (D.val - 3 + 28) := by decide

private theorem clock28Price {d D u v : ℕ} (hmin : 11 ≤ D) (hmax : D ≤ 15)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 28 * v) :
    2 ^ 4 * v ≤ 2 ^ d * u := by
  have hcoeff := (clock28Budget ⟨D, by omega⟩ hmin).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : D - 3 + 28 ≤ d + 28))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 28) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoeff).trans (Nat.le_add_left _ _)

private theorem clock28ShallowComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 11 ≤ D) (hhi : D ≤ 15) (hv : Odd v) (h9 : v % 39366 = 2957)
    (h13res : D = 15 → v % 3188646 = 1420133) (hprice : 2 ^ 4 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((clock28LowerOffset D + 3 ^ clock28LowerExcess D * v) / 3 ^ clock28LowerDenominatorExponent D) := by
  have h7 : v % 4374 = 2957 := by rw [← Nat.mod_mod_of_dvd v (by decide : 4374 ∣ 39366), h9]
  have h11 := triplingAgreement_of_clockTwentyEightPlusThird hp hW h9 (by omega) hbelow
  have h13 : P v ↔ P (2 + 3 * v) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm (3 * v) 2] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock28D13Checked h7 hprice hbelow
  have h14 : P v ↔ P (1 + 3 * v) := by
    simpa [triplingMixedPhaseLabel] using
      (triplingRationalBridgePhase hp (X := v) (n := 0) (E := 1) (i := 0) hv (by decide)).symm
  have h15 (h : D = 15) : P v ↔ P ((202 + v) / 243) := by
    simpa only [one_mul, add_zero, Nat.div_one, Nat.add_comm v 202] using
      triplingAgreement_of_dividedAffineCofactorPath hp hW (by decide) (by decide) (by decide) (by decide)
        clock28D15Checked (h13res h) hprice hbelow
  interval_cases D <;> norm_num [clock28LowerOffset, clock28LowerExcess, clock28LowerDenominatorExponent]
  all_goals first | exact h11 | exact h13 | exact h14 | exact h15 rfl

/-- Low clock-28 middle phases use the exact rational landings, and all
remaining middle and late phases use the twelve-bit cofactor return. -/
theorem triplingAgreement_of_clockTwentyEightShallowMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 11 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 28 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases hd : 13 ≤ d
  · exact triplingAgreement_of_clockTwentyEightDeepReturn hp hW hd (by omega) hphase hshape hv hadm hbelow
  have hDmax : D ≤ 15 := by omega
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 28 * v by positivity)) hshape
  have h9 : v % 39366 = 2957 :=
    triplingUpperCofactorResidue (m := 9) (r := 2957) (by omega) (by decide) hshape hv (by decide)
  have h13res (h : D = 15) : v % 3188646 = 1420133 :=
    triplingUpperCofactorResidue (m := 13) (r := 1420133) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock28MiddleLabel hp (shortcutFork_halvings d u)).trans
    (clock28MiddleLabel hp (triplingClockTwentyEightShallowMiddleLanding hDlo hDmax hshape))
  have hu' := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 28) hphase hshape
  have hcmp := clock28ShallowComparison hp hW hDlo hDmax hv h9 h13res
    (clock28Price hDlo hDmax hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hu'.symm)

#print axioms triplingAgreement_of_minusFortySevenAtEight
#print axioms triplingAgreement_of_clockTwentyEightPlusThird
#print axioms triplingClockTwentyEightShallowMiddleLanding
#print axioms triplingAgreement_of_clockTwentyEightShallowMiddle

end CollatzConjecture
