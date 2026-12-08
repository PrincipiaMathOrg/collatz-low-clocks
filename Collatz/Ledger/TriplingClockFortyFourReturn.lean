import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 600000

private theorem lightCofactorSuffixChecked :
    earlySignedCheck ⟨171047, 373248⟩ ⟨243515, 531441⟩
      0 (9, 0) ⟨33785, 73728⟩
      [⟨171046, 9, 0, 0, false, 9, 5, false⟩,
        ⟨171028, 9, 0, 0, false, 9, 9, false⟩] = true := by decide

/-- Two unit-price comparisons take a full affine progression to a common
upper label. The callers may remove any uniform halvings after that label. -/
theorem triplingAgreement_of_lightCofactorSuffix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b j : ℕ} (hprice : 171046 + 373248 * j < b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (33785 + 73728 * j) ↔ P (243515 + 531441 * j) := by
  have hfund : (⟨171047, 373248⟩ : EarlySignedAffine).value j ≤ b := by
    change 171047 + 373248 * j ≤ b
    omega
  exact earlySignedCheck_sound hp hW lightCofactorSuffixChecked j hfund hbelow

private theorem clock44EvenChecked :
    earlySignedCheck ⟨2 ^ 16 * 243515, 2 ^ 16 * 19131876⟩ ⟨33785, 2654208⟩
      0 (0, 0) ⟨38, 2916⟩
      [⟨4950, 9, 0, 2, true, 2, 9, true⟩,
        ⟨1242, 7, 0, 3, true, 2, 0, true⟩,
        ⟨304074, 15, 0, 4, false, 6, 14, true⟩] = true := by decide

private theorem clock44OddChecked :
    earlySignedCheck ⟨2 ^ 16 * 9809453, 2 ^ 16 * 19131876⟩ ⟨1360889, 2654208⟩
      0 (0, 0) ⟨1496, 2916⟩
      [⟨382977, 10, 0, 2, true, 0, 8, true⟩,
        ⟨47874, 7, 0, 1, true, 6, 3, true⟩,
        ⟨191511, 9, 0, 3, true, 5, 7, true⟩,
        ⟨12248010, 15, 0, 4, false, 5, 11, true⟩] = true := by decide

theorem triplingClock44_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 9565938 = 243515) (hraw : 2 ^ 16 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((v + 5803) / 6561) ↔ P v := by
  let k := v / 9565938
  let j := k / 2
  have hv : v = 243515 + 9565938 * k := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  by_cases he : k % 2 = 0
  · have hbase : v = 243515 + 19131876 * j := by dsimp [j]; omega
    have hw : (v + 5803) / 6561 = 38 + 2916 * j := by omega
    have hfund : (⟨2 ^ 16 * 243515, 2 ^ 16 * 19131876⟩ : EarlySignedAffine).value j ≤ b := by
      change 2 ^ 16 * 243515 + (2 ^ 16 * 19131876) * j ≤ b
      rw [mul_assoc, ← mul_add, ← hbase]
      exact hraw
    have hprefix := earlySignedCheck_sound hp hW clock44EvenChecked j hfund hbelow
    change P (38 + 2916 * j) ↔ P (33785 + 2654208 * j) at hprefix
    have hsuffix := triplingAgreement_of_lightCofactorSuffix hp hW (j := 36 * j) (by omega) hbelow
    have hleft : 33785 + 73728 * (36 * j) = 33785 + 2654208 * j := by omega
    have hright : 243515 + 531441 * (36 * j) = v := by omega
    rw [hleft, hright] at hsuffix
    rw [hw]
    exact hprefix.trans hsuffix
  · have hbase : v = 9809453 + 19131876 * j := by dsimp [j]; omega
    have hw : (v + 5803) / 6561 = 1496 + 2916 * j := by omega
    have hfund : (⟨2 ^ 16 * 9809453, 2 ^ 16 * 19131876⟩ : EarlySignedAffine).value j ≤ b := by
      change 2 ^ 16 * 9809453 + (2 ^ 16 * 19131876) * j ≤ b
      rw [mul_assoc, ← mul_add, ← hbase]
      exact hraw
    have hprefix := earlySignedCheck_sound hp hW clock44OddChecked j hfund hbelow
    change P (1496 + 2916 * j) ↔ P (1360889 + 2654208 * j) at hprefix
    have hsuffix := triplingAgreement_of_lightCofactorSuffix hp hW (j := 18 + 36 * j) (by omega) hbelow
    have hleft : 33785 + 73728 * (18 + 36 * j) = 1360889 + 2654208 * j := by omega
    have hright : 243515 + 531441 * (18 + 36 * j) = v := by omega
    rw [hleft, hright] at hsuffix
    rw [hw]
    exact hprefix.trans hsuffix

theorem triplingAgreement_of_clockFortyFourReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 44 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 9565938 = 243515 :=
    triplingUpperCofactorResidue (m := 14) (r := 243515) (by omega) (by decide)
      hshape hv (by decide)
  have hcmp := triplingClock44_cofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 16 + 28 ≤ 44) hmax hphase hshape) hbelow
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 8) (E := 0) (A := 5803) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, Nat.add_comm 5803 v, show (3 : ℕ) ^ 8 = 6561 by decide] using hcmp

#print axioms triplingAgreement_of_lightCofactorSuffix
#print axioms triplingClock44_cofactor
#print axioms triplingAgreement_of_clockFortyFourReturn

end CollatzConjecture
