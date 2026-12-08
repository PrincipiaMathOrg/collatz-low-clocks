import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 600000

private theorem clock45MultipleOfFourChecked :
    earlySignedCheck ⟨2 ^ 17 * 7296211, 2 ^ 17 * 38263752⟩ ⟨7296211, 38263752⟩
      0 (10, 0) ⟨3338, 17496⟩
      [⟨569676, 12, 0, 1, false, 0, 9, true⟩,
        ⟨284823, 11, 0, 3, true, 12, 11, true⟩,
        ⟨18219978, 17, 0, 4, false, 5, 11, true⟩,
        ⟨10248742, 13, 2, 0, false, 9, 5, false⟩,
        ⟨10248724, 13, 2, 0, false, 9, 9, false⟩] = true := by decide

private theorem clock45OddChecked :
    earlySignedCheck ⟨2 ^ 17 * 16862149, 2 ^ 17 * 19131876⟩ ⟨16862149, 19131876⟩
      0 (10, 0) ⟨7712, 8748⟩
      [⟨84213684, 17, 0, 2, false, 2, 17, false⟩,
        ⟨42106824, 16, 0, 3, true, 11, 10, true⟩,
        ⟨92521, 4, 2, 0, true, 14, 2, true⟩,
        ⟨84215628, 17, 0, 2, true, 4, 17, false⟩,
        ⟨23685652, 12, 2, 0, false, 12, 7, false⟩] = true := by decide

private theorem clock45TwoModFourChecked :
    earlySignedCheck ⟨2 ^ 17 * 26428087, 2 ^ 17 * 38263752⟩ ⟨26428087, 38263752⟩
      0 (10, 0) ⟨12086, 17496⟩
      [⟨2062668, 12, 0, 1, false, 0, 9, true⟩,
        ⟨290062, 6, 2, 0, false, 8, 2, true⟩,
        ⟨773497, 9, 1, 0, false, 3, 6, true⟩,
        ⟨1031319, 11, 0, 3, true, 6, 8, true⟩,
        ⟨65995722, 17, 0, 4, false, 5, 11, true⟩,
        ⟨37122598, 13, 2, 0, false, 9, 5, false⟩,
        ⟨37122580, 13, 2, 0, false, 9, 9, false⟩] = true := by decide

private theorem clock45Chart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v r m a n j : ℕ} {path : List EarlySignedStep}
    (hv : v = r + m * j) (hw : (v + 3995) / 2187 = a + n * j)
    (hc : earlySignedCheck ⟨2 ^ 17 * r, 2 ^ 17 * m⟩ ⟨r, m⟩ 0 (10, 0) ⟨a, n⟩ path = true)
    (hraw : 2 ^ 17 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P ((v + 3995) / 2187) ↔ P v := by
  have hprice : (⟨2 ^ 17 * r, 2 ^ 17 * m⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 17 * r + (2 ^ 17 * m) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcmp := earlySignedCheck_sound hp hW hc j hprice hbelow
  change P (a + n * j) ↔ P (r + m * j) at hcmp
  rwa [← hw, ← hv] at hcmp

/-- Split the forced clock-45 progression by the parity of its parameter and,
on the even branch, repair the single failed affine join in the second residue. -/
theorem triplingClock45_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 9565938 = 7296211) (hraw : 2 ^ 17 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((v + 3995) / 2187) ↔ P v := by
  let k := v / 9565938
  have hv : v = 7296211 + 9565938 * k := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  by_cases ho : k % 2 = 1
  · have hbase : v = 16862149 + 19131876 * (k / 2) := by omega
    have hw : (v + 3995) / 2187 = 7712 + 8748 * (k / 2) := by omega
    exact clock45Chart hp hW hbase hw clock45OddChecked hraw hbelow
  by_cases h₀ : k % 4 = 0
  · have hbase : v = 7296211 + 38263752 * (k / 4) := by omega
    have hw : (v + 3995) / 2187 = 3338 + 17496 * (k / 4) := by omega
    exact clock45Chart hp hW hbase hw clock45MultipleOfFourChecked hraw hbelow
  · have hbase : v = 26428087 + 38263752 * (k / 4) := by omega
    have hw : (v + 3995) / 2187 = 12086 + 17496 * (k / 4) := by omega
    exact clock45Chart hp hW hbase hw clock45TwoModFourChecked hraw hbelow

theorem triplingAgreement_of_clockFortyFiveReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 45 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 9565938 = 7296211 :=
    triplingUpperCofactorResidue (m := 14) (r := 7296211) (by omega) (by decide)
      hshape hv (by decide)
  have hcmp := triplingClock45_cofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 17 + 28 ≤ 45) hmax hphase hshape) hbelow
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 7) (E := 0) (A := 3995) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, Nat.add_comm 3995 v, show (3 : ℕ) ^ 7 = 2187 by decide] using hcmp

#print axioms triplingClock45_cofactor
#print axioms triplingAgreement_of_clockFortyFiveReturn

end CollatzConjecture
