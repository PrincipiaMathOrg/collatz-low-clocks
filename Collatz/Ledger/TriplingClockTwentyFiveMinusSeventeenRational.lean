import Collatz.Ledger.TriplingClockTwentyFiveReserveReturn

namespace CollatzConjecture

set_option maxRecDepth 14000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1300

private def clock25MinusSeventeenRationalBudget : EarlySignedAffine :=
  ⟨94043995507851257, 121597189939003392⟩

private theorem clock25MinusSeventeenRationalChecked :
    earlySignedCheck clock25MinusSeventeenRationalBudget
      ⟨1374259697692659100, 1776893001870606336⟩ 0 (51, 20)
      ⟨79246739149466628019, 102464604362751399936⟩
      [⟨2539187878711983912, 52, 0, 3, true, 11, 52, false⟩] = true := by decide

/-- The rational signed reference meets the upper label through the minus-one
cycle and the lower landing through the positive cycle, at a single strict price. -/
theorem triplingAgreement_of_clockTwentyFiveMinusSeventeenRationalCofactor
    {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hternary : v % 50031545098999707 = 46803257750091838)
    (hbinary : v % 2048 = 1971) (hprice : v ≤ 840 * b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  let j := v / 102464604362751399936
  have hb : Nat.ModEq 2048 v 79246739149466628019 := hbinary
  have ht : Nat.ModEq 50031545098999707 v 79246739149466628019 := hternary
  have hr : v % 102464604362751399936 = 79246739149466628019 :=
    (Nat.modEq_and_modEq_iff_modEq_mul
      (by decide : Nat.Coprime 2048 50031545098999707)).mp ⟨hb, ht⟩
  have hv : v = 79246739149466628019 + 102464604362751399936 * j := by
    rw [← hr]
    exact (Nat.mod_add_div v 102464604362751399936).symm
  have hfund : clock25MinusSeventeenRationalBudget.value j ≤ b := by
    have hs : 840 * clock25MinusSeventeenRationalBudget.value j ≤ v := by
      rw [hv]
      change 840 * (94043995507851257 + 121597189939003392 * j) ≤ _
      rw [mul_add, ← mul_assoc]
      exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right j (by decide))
    exact Nat.le_of_mul_le_mul_left (hs.trans hprice) (by decide)
  have hF : (104444 + 2 ^ 10 * v) / 3 ^ 10 =
      1374259697692659100 + 1776893001870606336 * j := by
    rw [show 104444 + 2 ^ 10 * v = 3 ^ 10 *
      (1374259697692659100 + 1776893001870606336 * j) by rw [hv]; ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < (3 : ℕ) ^ 10)]
  have hpath := earlySignedCheck_sound hp hW clock25MinusSeventeenRationalChecked j hfund hbelow
  change P (79246739149466628019 + 102464604362751399936 * j) ↔
    P (1374259697692659100 + 1776893001870606336 * j) at hpath
  rw [← hv, ← hF] at hpath
  exact hpath.symm

theorem triplingAgreement_of_clockTwentyFiveMinusSeventeenRationalReturn
    {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 19 ≤ d) (hDlo : 35 ≤ D) (hDhi : D ≤ 42)
    (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbinary : v % 2048 = 1971)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 100063090197999414 = 96834802849091545 :=
    triplingUpperCofactorResidue (m := 35) (r := 96834802849091545) hDlo
      (by decide) hshape hv (by decide)
  have hternary : v % 50031545098999707 = 46803257750091838 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 50031545098999707 ∣ 100063090197999414), hres]
  have hsmall : v ≤ 6 * (2 ^ d * u) := by
    simpa using triplingUpperCofactor_budget_of_topProfile (A := 1) (B := 6)
      hDhi hphase hshape (by decide)
  have hprice : v ≤ 840 * (2 ^ d * u) :=
    hsmall.trans (Nat.mul_le_mul_right _ (by decide))
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW hd hDhi hphase (by decide)
    hshape hadm (triplingAgreement_of_clockTwentyFiveMinusSeventeenRationalCofactor
      hp hW hternary hbinary hprice hbelow) hbelow

#print axioms triplingAgreement_of_clockTwentyFiveMinusSeventeenRationalCofactor
#print axioms triplingAgreement_of_clockTwentyFiveMinusSeventeenRationalReturn

end CollatzConjecture
