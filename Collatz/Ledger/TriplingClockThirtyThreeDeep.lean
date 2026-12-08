import Collatz.Ledger.TriplingClockThirtyFourDeep

namespace CollatzConjecture

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

private theorem clock33CofactorChecked :
    earlySignedCheck ⟨2 ^ 5 * 44336665, 2 ^ 5 * 86093442⟩ ⟨44336665, 86093442⟩
      0 (6, 0) ⟨399030002, 774840978⟩
      [⟨196829596, 19, 0, 0, false, 0, 18, false⟩,
       ⟨35031439, 7, 6, 0, false, 18, 6, false⟩] = true := by decide

/-- Two rational affine helpers pass through the adjacent label on
the entire odd clock-33 progression. -/
theorem triplingClock33_deepCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 86093442 = 44336665) (hraw : 2 ^ 5 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (17 + 9 * v) ↔ P v := by
  let k := v / 86093442
  have hv : v = 44336665 + 86093442 * k := by
    rw [← hres]
    exact (Nat.mod_add_div v 86093442).symm
  have hbound : (⟨2 ^ 5 * 44336665, 2 ^ 5 * 86093442⟩ : EarlySignedAffine).value k ≤ b := by
    change 2 ^ 5 * 44336665 + (2 ^ 5 * 86093442) * k ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have h := earlySignedCheck_sound hp hW clock33CofactorChecked k hbound hbelow
  change P (399030002 + 774840978 * k) ↔ P (44336665 + 86093442 * k) at h
  rw [← hv, ← show 17 + 9 * v = 399030002 + 774840978 * k by rw [hv]; ring] at h
  exact h

theorem triplingAgreement_of_clockThirtyThreeDeepReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 19 ≤ d) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 33 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 86093442 = 44336665 :=
    triplingUpperCofactorResidue (m := 16) (r := 44336665) (by omega) (by decide) hshape hv (by decide)
  have hconnect := triplingClock33_deepCofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 5 + 28 ≤ 33) hmax hphase hshape) hbelow
  exact triplingAgreement_of_eighteenBitClockReturn hp hW (E := 2) (A := 17)
    hd hmax hphase (by decide) hshape hadm (by decide) (by decide) hconnect hbelow

#print axioms triplingClock33_deepCofactor
#print axioms triplingAgreement_of_clockThirtyThreeDeepReturn

end CollatzConjecture
