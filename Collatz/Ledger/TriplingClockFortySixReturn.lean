import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private theorem clock46ChainChecked :
    earlySignedCheck ⟨2 ^ 18 * 1256621, 2 ^ 18 * 9565938⟩ ⟨1256621, 9565938⟩
      0 (11, 0) ⟨1727, 13122⟩
      [⟨196428, 11, 0, 1, false, 0, 10, true⟩,
        ⟨98199, 10, 0, 3, true, 11, 10, true⟩,
        ⟨6276042, 16, 0, 4, false, 5, 11, true⟩,
        ⟨3530278, 12, 2, 0, false, 9, 5, false⟩,
        ⟨3530260, 12, 2, 0, false, 9, 9, false⟩] = true := by decide

/-- The same affine comparisons work at both binary parities of the cofactor parameter. -/
theorem triplingClock46_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 9565938 = 1256621) (hraw : 2 ^ 18 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((v + 2362) / 729) ↔ P v := by
  let j := v / 9565938
  have hv : v = 1256621 + 9565938 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hx : (v + 2362) / 729 = 1727 + 13122 * j := by rw [hv]; omega
  have hprice : (⟨2 ^ 18 * 1256621, 2 ^ 18 * 9565938⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 18 * 1256621 + (2 ^ 18 * 9565938) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcmp := earlySignedCheck_sound hp hW clock46ChainChecked j hprice hbelow
  change P (1727 + 13122 * j) ↔ P (1256621 + 9565938 * j) at hcmp
  rwa [← hx, ← hv] at hcmp

theorem triplingAgreement_of_clockFortySixReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 46 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 9565938 = 1256621 :=
    triplingUpperCofactorResidue (m := 14) (r := 1256621) (by omega) (by decide)
      hshape hv (by decide)
  have hcmp := triplingClock46_cofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 18 + 28 ≤ 46) hmax hphase hshape) hbelow
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 6) (E := 0) (A := 2362) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, Nat.add_comm 2362 v, show (3 : ℕ) ^ 6 = 729 by decide] using hcmp

#print axioms triplingClock46_cofactor
#print axioms triplingAgreement_of_clockFortySixReturn

end CollatzConjecture
