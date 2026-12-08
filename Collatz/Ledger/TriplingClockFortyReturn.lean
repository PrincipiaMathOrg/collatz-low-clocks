import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 650000

private theorem clock40EvenChecked :
    earlySignedCheck ⟨2 ^ 12 * 27811085, 2 ^ 12 * 57395628⟩ ⟨27811085, 57395628⟩
      0 (6, 1) ⟨472, 972⟩
      [⟨22608, 6, 0, 2, false, 1, 5, true⟩,
       ⟨1446849, 12, 0, 3, true, 6, 12, true⟩,
       ⟨11574846, 15, 0, 3, false, 12, 15, false⟩,
       ⟨3255427, 10, 2, 0, true, 15, 10, false⟩,
       ⟨5787426, 14, 0, 1, true, 10, 14, false⟩,
       ⟨1446859, 12, 0, 0, true, 14, 12, false⟩,
       ⟨228898, 3, 4, 0, false, 12, 3, false⟩,
       ⟨2746774, 5, 5, 0, false, 3, 5, false⟩,
       ⟨32961286, 7, 6, 0, false, 4, 6, false⟩] = true := by decide

private theorem clock40OddChecked :
    earlySignedCheck ⟨2 ^ 12 * 56508899, 2 ^ 12 * 57395628⟩ ⟨56508899, 57395628⟩
      0 (6, 1) ⟨958, 972⟩
      [⟨45936, 6, 0, 2, false, 1, 5, true⟩,
       ⟨5879655, 13, 0, 3, false, 6, 13, true⟩,
       ⟨11759394, 14, 0, 1, true, 13, 14, false⟩,
       ⟨5581126, 5, 5, 0, false, 14, 5, false⟩,
       ⟨66973510, 7, 6, 0, false, 4, 6, false⟩] = true := by decide

/-- Truncating at the first parity change gives three joins of the form
(a) and (3a+1). The odd lane merges freely and the even lane joins
the corresponding plus-two endpoints with the same cofactor budget. -/
theorem triplingClock40_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 28697814 = 27811085) (hraw : 2 ^ 12 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((v + 60043) / 59049) ↔ P v := by
  let t := v / 28697814
  let j := t / 2
  have hv : v = 27811085 + 28697814 * t := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  by_cases he : t % 2 = 0
  · have hbase : v = 27811085 + 57395628 * j := by dsimp [j]; omega
    have hw : (v + 60043) / 59049 = 472 + 972 * j := by omega
    have hfund : (⟨2 ^ 12 * 27811085, 2 ^ 12 * 57395628⟩ : EarlySignedAffine).value j ≤ b := by
      change 2 ^ 12 * 27811085 + (2 ^ 12 * 57395628) * j ≤ b
      rw [mul_assoc, ← mul_add, ← hbase]
      exact hraw
    have hchart := earlySignedCheck_sound hp hW clock40EvenChecked j hfund hbelow
    change P (472 + 972 * j) ↔ P (27811085 + 57395628 * j) at hchart
    rwa [← hw, ← hbase] at hchart
  · have hbase : v = 56508899 + 57395628 * j := by dsimp [j]; omega
    have hw : (v + 60043) / 59049 = 958 + 972 * j := by omega
    have hfund : (⟨2 ^ 12 * 56508899, 2 ^ 12 * 57395628⟩ : EarlySignedAffine).value j ≤ b := by
      change 2 ^ 12 * 56508899 + (2 ^ 12 * 57395628) * j ≤ b
      rw [mul_assoc, ← mul_add, ← hbase]
      exact hraw
    have hchart := earlySignedCheck_sound hp hW clock40OddChecked j hfund hbelow
    change P (958 + 972 * j) ↔ P (56508899 + 57395628 * j) at hchart
    rwa [← hw, ← hbase] at hchart

theorem triplingAgreement_of_clockFortyReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 40 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 28697814 = 27811085 :=
    triplingUpperCofactorResidue (m := 15) (r := 27811085) (by omega) (by decide)
      hshape hv (by decide)
  have hcmp := triplingClock40_cofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 12 + 28 ≤ 40) hmax hphase hshape) hbelow
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 10) (E := 0) (A := 60043) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, Nat.add_comm 60043 v, show (3 : ℕ) ^ 10 = 59049 by decide] using hcmp

#print axioms triplingClock40_cofactor
#print axioms triplingAgreement_of_clockFortyReturn

end CollatzConjecture
