import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private theorem clock47ChainChecked :
    earlySignedCheck ⟨2 ^ 19 * 3019795, 2 ^ 19 * 9565938⟩ ⟨3019795, 9565938⟩
      0 (9, 1) ⟨2072, 6561⟩
      [⟨921, 2, 0, 1, true, 0, 2, true⟩,
        ⟨30163914, 17, 0, 4, false, 2, 17, true⟩,
        ⟨16967206, 13, 2, 0, false, 17, 13, false⟩,
        ⟨3181348, 9, 3, 0, false, 13, 9, false⟩] = true := by decide

/-- The two numerical-price helpers extend the fixed cofactor comparison
to the smaller raw allowance at clock 47. -/
theorem triplingClock47_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 9565938 = 3019795) (hraw : 2 ^ 19 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((v + 1181) / 1458) ↔ P v := by
  let j := v / 9565938
  have hv : v = 3019795 + 9565938 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hx : (v + 1181) / 1458 = 2072 + 6561 * j := by rw [hv]; omega
  have hprice : (⟨2 ^ 19 * 3019795, 2 ^ 19 * 9565938⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 19 * 3019795 + (2 ^ 19 * 9565938) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcmp := earlySignedCheck_sound hp hW clock47ChainChecked j hprice hbelow
  change P (2072 + 6561 * j) ↔ P (3019795 + 9565938 * j) at hcmp
  rwa [← hx, ← hv] at hcmp

private theorem clock47Halve {v : ℕ} (hres : v % 9565938 = 3019795) :
    shortcutStep ((1181 + v) / 729) = (v + 1181) / 1458 := by
  have hv : v = 3019795 + 9565938 * (v / 9565938) := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  have hshape : (1181 + v) / 729 = 2 * ((v + 1181) / 1458) := by rw [hv]; omega
  rw [hshape]
  simpa only [iterate_one, pow_one] using shortcutFork_halvings 1 ((v + 1181) / 1458)

theorem triplingAgreement_of_clockFortySevenReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 47 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 9565938 = 3019795 :=
    triplingUpperCofactorResidue (m := 14) (r := 3019795) (by omega) (by decide)
      hshape hv (by decide)
  have hcmp := triplingClock47_cofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 19 + 28 ≤ 47) hmax hphase hshape) hbelow
  have hland : P ((1181 + v) / 729) ↔ P v :=
    ((hp _).trans (Iff.of_eq (congrArg P (clock47Halve hres)))).trans hcmp
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 6) (E := 0) (A := 1181) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, show (3 : ℕ) ^ 6 = 729 by decide] using hland

#print axioms triplingClock47_cofactor
#print axioms triplingAgreement_of_clockFortySevenReturn

end CollatzConjecture
