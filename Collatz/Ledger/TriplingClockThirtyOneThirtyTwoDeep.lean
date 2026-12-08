import Collatz.Ledger.TriplingClockThirtyFourDeep

namespace CollatzConjecture

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

private theorem clock32CofactorChecked :
    earlySignedCheck ⟨2 ^ 4 * 45626609, 2 ^ 4 * 86093442⟩ ⟨45626609, 86093442⟩
      0 (14, 0) ⟨136879838, 258280326⟩
      [⟨101278108, 18, 0, 0, false, 0, 17, false⟩,
       ⟨75958579, 16, 1, 0, true, 13, 11, false⟩,
       ⟨113937868, 15, 2, 0, false, 4, 3, false⟩] = true := by decide

private theorem clock31CofactorChecked :
    earlySignedCheck ⟨2 ^ 3 * 48206497, 2 ^ 3 * 86093442⟩ ⟨48206497, 86093442⟩
      0 (11, 1) ⟨48206504, 86093442⟩
      [⟨53502364, 17, 0, 0, false, 0, 16, false⟩,
       ⟨180570466, 14, 3, 0, false, 13, 10, false⟩,
       ⟨203141782, 11, 5, 0, false, 12, 9, false⟩] = true := by decide

/-- The two light replacements connect the clock-32 gap without a binary
price condition on the original single gap helper. -/
theorem triplingClock32_deepCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 86093442 = 45626609) (hraw : 2 ^ 4 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (11 + 3 * v) ↔ P v := by
  let k := v / 86093442
  have hv : v = 45626609 + 86093442 * k := by
    rw [← hres]
    exact (Nat.mod_add_div v 86093442).symm
  have hbound : (⟨2 ^ 4 * 45626609, 2 ^ 4 * 86093442⟩ : EarlySignedAffine).value k ≤ b := by
    change 2 ^ 4 * 45626609 + (2 ^ 4 * 86093442) * k ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have h := earlySignedCheck_sound hp hW clock32CofactorChecked k hbound hbelow
  change P (136879838 + 258280326 * k) ↔ P (45626609 + 86093442 * k) at h
  rw [← hv, ← show 11 + 3 * v = 136879838 + 258280326 * k by rw [hv]; ring] at h
  exact h

/-- The clock-31 gap uses a different pair of light comparisons at the
same raw cofactor progression. -/
theorem triplingClock31_deepCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 86093442 = 48206497) (hraw : 2 ^ 3 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (7 + v) ↔ P v := by
  let k := v / 86093442
  have hv : v = 48206497 + 86093442 * k := by
    rw [← hres]
    exact (Nat.mod_add_div v 86093442).symm
  have hbound : (⟨2 ^ 3 * 48206497, 2 ^ 3 * 86093442⟩ : EarlySignedAffine).value k ≤ b := by
    change 2 ^ 3 * 48206497 + (2 ^ 3 * 86093442) * k ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have h := earlySignedCheck_sound hp hW clock31CofactorChecked k hbound hbelow
  change P (48206504 + 86093442 * k) ↔ P (48206497 + 86093442 * k) at h
  rw [← hv, ← show 7 + v = 48206504 + 86093442 * k by rw [hv]; ring] at h
  exact h

theorem triplingAgreement_of_clockThirtyTwoDeepReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 19 ≤ d) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 32 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 86093442 = 45626609 :=
    triplingUpperCofactorResidue (m := 16) (r := 45626609) (by omega) (by decide) hshape hv (by decide)
  have hconnect := triplingClock32_deepCofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 4 + 28 ≤ 32) hmax hphase hshape) hbelow
  exact triplingAgreement_of_eighteenBitClockReturn hp hW (E := 1) (A := 11)
    hd hmax hphase (by decide) hshape hadm (by decide) (by decide) hconnect hbelow

theorem triplingAgreement_of_clockThirtyOneDeepReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 19 ≤ d) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 31 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 86093442 = 48206497 :=
    triplingUpperCofactorResidue (m := 16) (r := 48206497) (by omega) (by decide) hshape hv (by decide)
  have hconnect := triplingClock31_deepCofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 3 + 28 ≤ 31) hmax hphase hshape) hbelow
  apply triplingAgreement_of_eighteenBitClockReturn hp hW (E := 0) (A := 7)
    hd hmax hphase (by decide) hshape hadm (by decide) (by decide) _ hbelow
  simpa only [pow_zero, one_mul] using hconnect

#print axioms triplingClock32_deepCofactor
#print axioms triplingClock31_deepCofactor
#print axioms triplingAgreement_of_clockThirtyTwoDeepReturn
#print axioms triplingAgreement_of_clockThirtyOneDeepReturn

end CollatzConjecture
