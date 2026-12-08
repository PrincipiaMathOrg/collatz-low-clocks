import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private theorem clock48ChainChecked :
    earlySignedCheck ⟨2 ^ 20 * 2307059, 2 ^ 20 * 3188646⟩ ⟨2307059, 3188646⟩
      0 (17, 1) ⟨9497, 13122⟩
      [⟨4322322, 13, 0, 4, true, 1, 13, true⟩,
        ⟨4221, 3, 0, 2, true, 13, 3, true⟩,
        ⟨4320864, 13, 0, 4, false, 3, 13, true⟩,
        ⟨69133692, 17, 0, 1, false, 13, 17, false⟩] = true := by
  decide

/-- Three full-cap comparisons and one comparison at its numerical price
join the two cofactors on the whole clock-48 progression. -/
theorem triplingClock48_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 3188646 = 2307059) (hraw : 2 ^ 20 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((v + 712) / 243) ↔ P v := by
  let j := v / 3188646
  have hv : v = 2307059 + 3188646 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hw : (v + 712) / 243 = 9497 + 13122 * j := by rw [hv]; omega
  have hprice : (⟨2 ^ 20 * 2307059, 2 ^ 20 * 3188646⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 20 * 2307059 + (2 ^ 20 * 3188646) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcmp := earlySignedCheck_sound hp hW clock48ChainChecked j hprice hbelow
  change P (9497 + 13122 * j) ↔ P (2307059 + 3188646 * j) at hcmp
  rwa [← hw, ← hv] at hcmp

/-- Both exact drop profiles and the phase-26 direct replay land on the
same funded comparison at clock 48. -/
theorem triplingAgreement_of_clockFortyEightReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 48 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 3188646 = 2307059 :=
    triplingUpperCofactorResidue (m := 13) (r := 2307059) (by omega) (by decide)
      hshape hv (by decide)
  have hcmp := triplingClock48_cofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 20 + 28 ≤ 48) hmax hphase hshape) hbelow
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 5) (E := 0) (A := 712) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, Nat.add_comm 712 v, show (3 : ℕ) ^ 5 = 243 by decide] using hcmp

#print axioms triplingClock48_cofactor
#print axioms triplingAgreement_of_clockFortyEightReturn

end CollatzConjecture
