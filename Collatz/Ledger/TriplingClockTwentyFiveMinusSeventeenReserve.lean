import Collatz.Ledger.TriplingClockTwentyFiveCheapReturn

namespace CollatzConjecture

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

private def clock25MinusSeventeenBudget : EarlySignedAffine :=
  ⟨72352026767418269368300, 116450459770592056836096⟩

private theorem clock25MinusSeventeenChecked :
    earlySignedCheck clock25MinusSeventeenBudget
      ⟨5018779346633223785884, 8077716527296737705984⟩ 0 (12, 11)
      ⟨289408107069673077473203, 465801839082368227344384⟩
      [⟨64312912682149572771814, 40, 17, 0, true, 11, 12, false⟩,
       ⟨53533646364087720382744, 54, 8, 0, true, 17, 31, false⟩,
       ⟨3345852897755482523923, 50, 8, 0, true, 16, 12, false⟩] = true := by decide

private theorem clock25MinusSeventeenResidue {v : ℕ}
    (hres : v % 1694577218886 = 1576830288847)
    (hbits : v % 549755813888 = 549755813811) :
    v % 465801839082368227344384 = 289408107069673077473203 := by
  have hbinary : Nat.ModEq 549755813888 v 289408107069673077473203 := hbits
  have hternary : Nat.ModEq 847288609443 v 289408107069673077473203 := by
    unfold Nat.ModEq
    rw [← Nat.mod_mod_of_dvd v (by decide : 847288609443 ∣ 1694577218886), hres]
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 549755813888 847288609443)).mp ⟨hbinary, hternary⟩

/-- The signed bridge enters the cheap suffix after its largest helper. -/
theorem triplingAgreement_of_clockTwentyFiveMinusSeventeenCofactor
    {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 1694577218886 = 1576830288847)
    (hbits : v % 549755813888 = 549755813811) (hprice : v ≤ 4 * b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  let j := v / 465801839082368227344384
  have hr := clock25MinusSeventeenResidue hres hbits
  have hv : v = 289408107069673077473203 + 465801839082368227344384 * j := by
    rw [← hr]
    exact (Nat.mod_add_div v 465801839082368227344384).symm
  have hraw : 4 * clock25MinusSeventeenBudget.value j + 3 = v := by
    change 4 * (72352026767418269368300 + 116450459770592056836096 * j) + 3 = v
    rw [hv]
    ring
  have hfund : clock25MinusSeventeenBudget.value j ≤ b := by omega
  have hF : (104444 + 2 ^ 10 * v) / 3 ^ 10 =
      5018779346633223785884 + 8077716527296737705984 * j := by
    rw [show 104444 + 2 ^ 10 * v = 3 ^ 10 *
      (5018779346633223785884 + 8077716527296737705984 * j) by rw [hv]; ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < (3 : ℕ) ^ 10)]
  have hpath := earlySignedCheck_sound hp hW clock25MinusSeventeenChecked j hfund hbelow
  change P (289408107069673077473203 + 465801839082368227344384 * j) ↔
    P (5018779346633223785884 + 8077716527296737705984 * j) at hpath
  rw [← hv, ← hF] at hpath
  exact hpath.symm

theorem triplingAgreement_of_clockTwentyFiveMinusSeventeenReserve
    {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 19 ≤ d) (hDlo : 25 ≤ D) (hDhi : D ≤ 42)
    (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbits : v % 549755813888 = 549755813811) (hprice : v ≤ 4 * (2 ^ d * u))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 1694577218886 = 1576830288847 :=
    triplingUpperCofactorResidue (m := 25) (r := 1576830288847) hDlo
      (by decide) hshape hv (by decide)
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW hd hDhi hphase (by decide) hshape hadm
    (triplingAgreement_of_clockTwentyFiveMinusSeventeenCofactor hp hW hres hbits hprice hbelow) hbelow

private theorem clock25QuarterPhaseCoefficient :
    ∀ D : Fin 42, 3 ^ D.val ≤ 2 ^ (D.val + 24) := by decide

theorem triplingClockTwentyFiveQuarterBudget_of_profile {d D u v : ℕ} (hhi : D ≤ 41)
    (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) : v ≤ 4 * (2 ^ d * u) := by
  have hcoef : 3 ^ D ≤ 2 ^ (D + 24) := clock25QuarterPhaseCoefficient ⟨D, by omega⟩
  have hpow : (2 : ℕ) ^ (D + 24) ≤ 2 ^ (d + 27) := by
    apply Nat.pow_le_pow_right (by decide)
    omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (2 : ℕ) ^ 25)
  calc
    _ ≤ 3 ^ D * u := by rw [hshape]; exact Nat.le_add_left _ _
    _ ≤ 2 ^ (d + 27) * u := Nat.mul_le_mul_right _ (hcoef.trans hpow)
    _ = _ := by rw [show d + 27 = d + 25 + 2 by omega, pow_add, pow_add]; ring

#print axioms triplingAgreement_of_clockTwentyFiveMinusSeventeenCofactor
#print axioms triplingAgreement_of_clockTwentyFiveMinusSeventeenReserve
#print axioms triplingClockTwentyFiveQuarterBudget_of_profile

end CollatzConjecture
