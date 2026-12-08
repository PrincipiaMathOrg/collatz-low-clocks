import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 650000

private theorem clock39EvenChecked :
    earlySignedCheck ⟨2 ^ 11 * 12575449, 2 ^ 11 * 57395628⟩ ⟨12575449, 57395628⟩
      0 (5, 1) ⟨215, 972⟩
      [⟨5130, 5, 0, 3, false, 1, 4, true⟩,
       ⟨40905, 8, 0, 4, false, 4, 7, true⟩,
       ⟨5112, 5, 0, 2, false, 7, 4, true⟩,
       ⟨327105, 11, 0, 3, true, 5, 11, true⟩,
       ⟨2616894, 14, 0, 3, false, 11, 14, false⟩,
       ⟨736003, 9, 2, 0, true, 14, 9, false⟩,
       ⟨1308450, 13, 0, 1, true, 9, 13, false⟩,
       ⟨327115, 11, 0, 0, true, 13, 11, false⟩,
       ⟨1308466, 13, 0, 0, false, 11, 13, false⟩,
       ⟨5888098, 12, 2, 0, true, 13, 12, false⟩,
       ⟨621010, 4, 5, 0, false, 12, 4, false⟩,
       ⟨7452118, 6, 6, 0, false, 3, 5, false⟩] = true := by decide

private theorem clock39OddChecked :
    earlySignedCheck ⟨2 ^ 11 * 41273263, 2 ^ 11 * 57395628⟩ ⟨41273263, 57395628⟩
      0 (5, 1) ⟨701, 972⟩
      [⟨16794, 5, 0, 3, false, 1, 4, true⟩,
       ⟨134217, 8, 0, 4, false, 4, 7, true⟩,
       ⟨16776, 5, 0, 2, false, 7, 4, true⟩,
       ⟨8588862, 14, 0, 3, false, 5, 14, false⟩,
       ⟨2415619, 9, 2, 0, true, 14, 9, false⟩,
       ⟨4294434, 13, 0, 1, true, 9, 13, false⟩,
       ⟨2038186, 4, 5, 0, false, 13, 4, false⟩,
       ⟨24458230, 6, 6, 0, false, 3, 5, false⟩] = true := by decide

/-- The upper helpers from clock 40 retain their admissibility when the
cofactor coefficient is halved. The distinct lower and middle joins use
affine comparisons on the two actual parity lanes. -/
theorem triplingClock39_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 28697814 = 12575449) (hraw : 2 ^ 11 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((v + 120086) / 59049) ↔ P v := by
  let t := v / 28697814
  let j := t / 2
  have hv : v = 12575449 + 28697814 * t := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  by_cases he : t % 2 = 0
  · have hbase : v = 12575449 + 57395628 * j := by dsimp [j]; omega
    have hw : (v + 120086) / 59049 = 215 + 972 * j := by omega
    have hfund : (⟨2 ^ 11 * 12575449, 2 ^ 11 * 57395628⟩ : EarlySignedAffine).value j ≤ b := by
      change 2 ^ 11 * 12575449 + (2 ^ 11 * 57395628) * j ≤ b
      rw [mul_assoc, ← mul_add, ← hbase]
      exact hraw
    have hchart := earlySignedCheck_sound hp hW clock39EvenChecked j hfund hbelow
    change P (215 + 972 * j) ↔ P (12575449 + 57395628 * j) at hchart
    rwa [← hw, ← hbase] at hchart
  · have hbase : v = 41273263 + 57395628 * j := by dsimp [j]; omega
    have hw : (v + 120086) / 59049 = 701 + 972 * j := by omega
    have hfund : (⟨2 ^ 11 * 41273263, 2 ^ 11 * 57395628⟩ : EarlySignedAffine).value j ≤ b := by
      change 2 ^ 11 * 41273263 + (2 ^ 11 * 57395628) * j ≤ b
      rw [mul_assoc, ← mul_add, ← hbase]
      exact hraw
    have hchart := earlySignedCheck_sound hp hW clock39OddChecked j hfund hbelow
    change P (701 + 972 * j) ↔ P (41273263 + 57395628 * j) at hchart
    rwa [← hw, ← hbase] at hchart

theorem triplingAgreement_of_clockThirtyNineReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 39 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 28697814 = 12575449 :=
    triplingUpperCofactorResidue (m := 15) (r := 12575449) (by omega) (by decide)
      hshape hv (by decide)
  have hcmp := triplingClock39_cofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 11 + 28 ≤ 39) hmax hphase hshape) hbelow
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 10) (E := 0) (A := 120086) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, Nat.add_comm 120086 v, show (3 : ℕ) ^ 10 = 59049 by decide] using hcmp

#print axioms triplingClock39_cofactor
#print axioms triplingAgreement_of_clockThirtyNineReturn

end CollatzConjecture
