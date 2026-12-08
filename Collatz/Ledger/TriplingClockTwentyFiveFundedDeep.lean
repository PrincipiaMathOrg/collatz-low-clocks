import Collatz.Ledger.TriplingClockThirtyDeep
import Collatz.Ledger.TriplingClockTwentyNineAffine

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000

private def clock25FundedBudget : EarlySignedAffine := ⟨61409561, 548845692⟩

private theorem clock25FundedChecked :
    earlySignedCheck clock25FundedBudget ⟨1070333, 9565938⟩ 0 (12, 1)
      ⟨28898617, 258280326⟩
      [⟨60889267, 10, 6, 0, true, 1, 10, false⟩,
       ⟨85528956, 20, 0, 1, true, 10, 20, false⟩,
       ⟨334099, 12, 0, 0, true, 20, 12, false⟩] = true := by decide

/-! Three comparisons from the rational landing to the upper cofactor. -/
theorem triplingAgreement_of_clockTwentyFiveFundedCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 258280326 = 28898617) (hprice : 17 * v ≤ 8 * b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  let j := v / 258280326
  let F := (104444 + 2 ^ 10 * v) / 3 ^ 10
  have hv : v = 28898617 + 258280326 * j := by rw [← hres]; exact (Nat.mod_add_div v 258280326).symm
  have hfund : clock25FundedBudget.value j ≤ b := by
    change 61409561 + 548845692 * j ≤ b
    rw [hv] at hprice
    omega
  have hnum : 104444 + 2 ^ 10 * v = 3 ^ 10 * (501148 + 4478976 * j) := by
    rw [hv]
    norm_num
    omega
  have hf : F = 501148 + 4478976 * j := by
    dsimp only [F]
    rw [hnum, Nat.mul_div_cancel_left _ (by decide : 0 < (3 : ℕ) ^ 10)]
  have hx : (3 : ℤ) ^ 10 * (F : ℤ) = 104444 + 2 ^ (10 + 0 : ℕ) * (v : ℤ) := by
    simp only [Nat.add_zero]
    exact_mod_cast (show (3 : ℕ) ^ 10 * F = 104444 + 2 ^ 10 * v by rw [hf, ← hnum])
  have hland := triplingRationalReplay_scaled (m := 10) (k := 3) (g := 10) (E := 0)
    (A := 374) (by decide) hx (by decide) (by decide)
  have hlanding : shortcutStep^[10] F = 1070333 + 9565938 * j := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 27 by decide)
    calc
      27 * shortcutStep^[10] F = 374 + 3 ^ 0 * v := hland
      _ = 27 * (1070333 + 9565938 * j) := by rw [hv]; ring
  have hlabel (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hp _)
  have hentry := hlabel 10 F
  rw [hlanding] at hentry
  have hpath := earlySignedCheck_sound hp hW clock25FundedChecked j hfund hbelow
  change P (28898617 + 258280326 * j) ↔ P (1070333 + 9565938 * j) at hpath
  rw [← hv] at hpath
  exact hentry.trans hpath.symm

theorem triplingAgreement_of_clockTwentyFiveFundedDeep {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 19 ≤ d) (hmax : D ≤ 42) (hD : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hprice : 17 * v ≤ 8 * (2 ^ d * u)) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 258280326 = 28898617 :=
    triplingUpperCofactorResidue (m := 17) (r := 28898617) (by omega) (by decide) hshape hv (by decide)
  have hconnect := triplingAgreement_of_clockTwentyFiveFundedCofactor hp hW hres hprice hbelow
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW hd hmax hD (by decide) hshape hadm hconnect hbelow

#print axioms triplingAgreement_of_clockTwentyFiveFundedCofactor
#print axioms triplingAgreement_of_clockTwentyFiveFundedDeep

end CollatzConjecture
