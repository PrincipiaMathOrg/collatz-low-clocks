import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 650000

private theorem clock38EvenChecked :
    earlySignedCheck ⟨2 ^ 10 * 10801991, 2 ^ 10 * 172186884⟩ ⟨10801991, 172186884⟩
      0 (4, 1) ⟨62, 972⟩
      [⟨2943, 6, 0, 3, false, 1, 5, true⟩,
       ⟨732, 4, 0, 1, false, 5, 3, true⟩,
       ⟨46827, 10, 0, 2, true, 4, 10, true⟩,
       ⟨93664, 11, 0, 0, false, 10, 11, false⟩,
       ⟨30347146, 13, 4, 0, true, 11, 13, false⟩,
       ⟨1498584, 15, 0, 1, false, 13, 15, false⟩,
       ⟨5057722, 12, 3, 0, false, 15, 12, false⟩,
       ⟨485541316, 17, 4, 0, true, 11, 16, false⟩,
       ⟨3200590, 5, 7, 0, false, 16, 4, false⟩] = true := by decide

private theorem clock38OddChecked :
    earlySignedCheck ⟨2 ^ 10 * 96895433, 2 ^ 10 * 172186884⟩ ⟨96895433, 172186884⟩
      0 (4, 1) ⟨548, 972⟩
      [⟨26271, 6, 0, 3, false, 1, 5, true⟩,
       ⟨6564, 4, 0, 1, false, 5, 3, true⟩,
       ⟨840141, 11, 0, 2, false, 4, 11, true⟩,
       ⟨420076, 10, 0, 0, true, 11, 10, false⟩,
       ⟨33229, 0, 4, 0, false, 10, 0, true⟩,
       ⟨45368506, 12, 3, 0, false, 0, 12, false⟩,
       ⟨4355376580, 17, 4, 0, true, 11, 16, false⟩,
       ⟨28709758, 5, 7, 0, false, 16, 4, false⟩] = true := by decide

/-- The cofactor-scaled suffix has two light helpers in place of the
transported comparison that can meet a dyadic charge. -/
theorem triplingClock38_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 86093442 = 10801991) (hraw : 2 ^ 10 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((v + 181123) / 177147) ↔ P v := by
  let t := v / 86093442
  let j := t / 2
  have hv : v = 10801991 + 86093442 * t := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  by_cases he : t % 2 = 0
  · have hbase : v = 10801991 + 172186884 * j := by dsimp [j]; omega
    have hw : (v + 181123) / 177147 = 62 + 972 * j := by omega
    have hfund : (⟨2 ^ 10 * 10801991, 2 ^ 10 * 172186884⟩ : EarlySignedAffine).value j ≤ b := by
      change 2 ^ 10 * 10801991 + (2 ^ 10 * 172186884) * j ≤ b
      rw [mul_assoc, ← mul_add, ← hbase]
      exact hraw
    have hchart := earlySignedCheck_sound hp hW clock38EvenChecked j hfund hbelow
    change P (62 + 972 * j) ↔ P (10801991 + 172186884 * j) at hchart
    rwa [← hw, ← hbase] at hchart
  · have hbase : v = 96895433 + 172186884 * j := by dsimp [j]; omega
    have hw : (v + 181123) / 177147 = 548 + 972 * j := by omega
    have hfund : (⟨2 ^ 10 * 96895433, 2 ^ 10 * 172186884⟩ : EarlySignedAffine).value j ≤ b := by
      change 2 ^ 10 * 96895433 + (2 ^ 10 * 172186884) * j ≤ b
      rw [mul_assoc, ← mul_add, ← hbase]
      exact hraw
    have hchart := earlySignedCheck_sound hp hW clock38OddChecked j hfund hbelow
    change P (548 + 972 * j) ↔ P (96895433 + 172186884 * j) at hchart
    rwa [← hw, ← hbase] at hchart

theorem triplingAgreement_of_clockThirtyEightReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 38 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 86093442 = 10801991 :=
    triplingUpperCofactorResidue (m := 16) (r := 10801991) (by omega) (by decide)
      hshape hv (by decide)
  have hcmp := triplingClock38_cofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 10 + 28 ≤ 38) hmax hphase hshape) hbelow
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 11) (E := 0) (A := 181123) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, Nat.add_comm 181123 v, show (3 : ℕ) ^ 11 = 177147 by decide] using hcmp

#print axioms triplingClock38_cofactor
#print axioms triplingAgreement_of_clockThirtyEightReturn

end CollatzConjecture
