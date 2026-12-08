import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 600000

private theorem clock43EvenChecked :
    earlySignedCheck ⟨2 ^ 15 * 5269999, 2 ^ 15 * 19131876⟩ ⟨5269999, 19131876⟩
      0 (7, 1) ⟨805, 2916⟩
      [⟨824580, 12, 0, 4, true, 1, 11, true⟩,
        ⟨102816, 9, 0, 3, false, 9, 6, true⟩,
        ⟨6580146, 15, 0, 1, true, 7, 13, false⟩,
        ⟨346996, 6, 3, 0, false, 15, 6, false⟩,
        ⟨4163950, 8, 4, 0, false, 0, 2, false⟩] = true := by decide

private theorem clock43OneModFourChecked :
    earlySignedCheck ⟨2 ^ 15 * 14835937, 2 ^ 15 * 38263752⟩ ⟨14835937, 38263752⟩
      0 (7, 1) ⟨2263, 5832⟩
      [⟨2317572, 13, 0, 4, true, 1, 11, true⟩,
        ⟨289440, 10, 0, 3, false, 9, 6, true⟩,
        ⟨3473290, 12, 1, 0, true, 10, 12, false⟩,
        ⟨289422, 10, 0, 2, false, 10, 8, true⟩,
        ⟨976852, 7, 3, 0, false, 10, 7, false⟩,
        ⟨11722222, 9, 4, 0, false, 0, 2, false⟩] = true := by decide

private theorem clock43ThreeModFourChecked :
    earlySignedCheck ⟨2 ^ 15 * 33967813, 2 ^ 15 * 38263752⟩ ⟨33967813, 38263752⟩
      0 (7, 1) ⟨5179, 5832⟩
      [⟨5303556, 13, 0, 4, true, 1, 11, true⟩,
        ⟨662688, 10, 0, 3, false, 9, 6, true⟩,
        ⟨2236564, 7, 3, 0, false, 10, 7, false⟩,
        ⟨26838766, 9, 4, 0, false, 0, 2, false⟩] = true := by decide

private theorem clock43Chart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v r m a n j : ℕ} {path : List EarlySignedStep}
    (hv : v = r + m * j) (hw : (v + 11606) / 6561 = a + n * j)
    (hc : earlySignedCheck ⟨2 ^ 15 * r, 2 ^ 15 * m⟩ ⟨r, m⟩ 0 (7, 1) ⟨a, n⟩ path = true)
    (hraw : 2 ^ 15 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P ((v + 11606) / 6561) ↔ P v := by
  have hprice : (⟨2 ^ 15 * r, 2 ^ 15 * m⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 15 * r + (2 ^ 15 * m) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcmp := earlySignedCheck_sound hp hW hc j hprice hbelow
  change P (a + n * j) ↔ P (r + m * j) at hcmp
  rwa [← hw, ← hv] at hcmp

/-- A common prefix and final shortcut join all three parameter classes. Only
the middle attachment needs to change when the odd parameter is one modulo four. -/
theorem triplingClock43_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 9565938 = 5269999) (hraw : 2 ^ 15 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((v + 11606) / 6561) ↔ P v := by
  let k := v / 9565938
  have hv : v = 5269999 + 9565938 * k := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  by_cases he : k % 2 = 0
  · have hbase : v = 5269999 + 19131876 * (k / 2) := by omega
    have hw : (v + 11606) / 6561 = 805 + 2916 * (k / 2) := by omega
    exact clock43Chart hp hW hbase hw clock43EvenChecked hraw hbelow
  by_cases h₁ : k % 4 = 1
  · have hbase : v = 14835937 + 38263752 * (k / 4) := by omega
    have hw : (v + 11606) / 6561 = 2263 + 5832 * (k / 4) := by omega
    exact clock43Chart hp hW hbase hw clock43OneModFourChecked hraw hbelow
  · have hbase : v = 33967813 + 38263752 * (k / 4) := by omega
    have hw : (v + 11606) / 6561 = 5179 + 5832 * (k / 4) := by omega
    exact clock43Chart hp hW hbase hw clock43ThreeModFourChecked hraw hbelow

theorem triplingAgreement_of_clockFortyThreeReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 43 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 9565938 = 5269999 :=
    triplingUpperCofactorResidue (m := 14) (r := 5269999) (by omega) (by decide)
      hshape hv (by decide)
  have hcmp := triplingClock43_cofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 15 + 28 ≤ 43) hmax hphase hshape) hbelow
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 8) (E := 0) (A := 11606) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, Nat.add_comm 11606 v, show (3 : ℕ) ^ 8 = 6561 by decide] using hcmp

#print axioms triplingClock43_cofactor
#print axioms triplingAgreement_of_clockFortyThreeReturn

end CollatzConjecture
