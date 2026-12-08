import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

private theorem clock42ZeroChecked :
    earlySignedCheck ⟨2 ^ 14 * 5757029, 2 ^ 14 * 38263752⟩ ⟨5757029, 38263752⟩
      0 (10, 3) ⟨881, 5832⟩
      [⟨451332, 12, 0, 4, true, 3, 12, true⟩,
        ⟨56160, 9, 0, 3, false, 9, 6, true⟩,
        ⟨224632, 11, 0, 0, false, 1, 3, false⟩,
        ⟨32347018, 15, 2, 0, true, 10, 14, false⟩,
        ⟨1010836, 10, 2, 0, false, 12, 7, false⟩] = true := by decide

private theorem clock42OneChecked :
    earlySignedCheck ⟨2 ^ 14 * 15322967, 2 ^ 14 * 38263752⟩ ⟨15322967, 38263752⟩
      0 (10, 1) ⟨2339, 5832⟩
      [⟨149697, 9, 0, 2, true, 0, 6, true⟩,
        ⟨18714, 6, 0, 1, true, 6, 3, true⟩,
        ⟨1197828, 12, 0, 4, true, 2, 8, true⟩,
        ⟨149472, 9, 0, 3, false, 9, 6, true⟩,
        ⟨597880, 11, 0, 0, false, 1, 3, false⟩,
        ⟨229585924, 18, 1, 0, true, 6, 13, false⟩,
        ⟨86094730, 15, 2, 0, true, 13, 10, false⟩,
        ⟨2690452, 10, 2, 0, false, 12, 7, false⟩,
        ⟨1033133716, 17, 3, 0, true, 10, 17, false⟩,
        ⟨290568862, 12, 5, 0, false, 12, 7, false⟩] = true := by decide

private theorem clock42TwoChecked :
    earlySignedCheck ⟨2 ^ 14 * 24888905, 2 ^ 14 * 38263752⟩ ⟨24888905, 38263752⟩
      0 (13, 3) ⟨3797, 5832⟩
      [⟨243009, 9, 0, 2, true, 0, 6, true⟩,
        ⟨30378, 6, 0, 1, true, 6, 3, true⟩,
        ⟨1944324, 12, 0, 4, true, 2, 8, true⟩,
        ⟨242784, 9, 0, 3, false, 9, 6, true⟩,
        ⟨971128, 11, 0, 0, false, 1, 3, false⟩,
        ⟨139842442, 15, 2, 0, true, 10, 14, false⟩,
        ⟨4370068, 10, 2, 0, false, 12, 7, false⟩,
        ⟨471967363, 12, 5, 0, false, 8, 10, false⟩,
        ⟨104881636, 13, 3, 0, true, 7, 8, false⟩] = true := by decide

private theorem clock42ThreeChecked :
    earlySignedCheck ⟨2 ^ 14 * 34454843, 2 ^ 14 * 38263752⟩ ⟨34454843, 38263752⟩
      0 (2, 0) ⟨5255, 5832⟩
      [⟨336321, 9, 0, 2, true, 0, 6, true⟩,
        ⟨42042, 6, 0, 1, true, 6, 3, true⟩,
        ⟨2690820, 12, 0, 4, true, 2, 8, true⟩,
        ⟨336096, 9, 0, 3, false, 9, 6, true⟩,
        ⟨1344376, 11, 0, 0, false, 1, 3, false⟩,
        ⟨516240388, 18, 1, 0, true, 6, 13, false⟩,
        ⟨193590154, 15, 2, 0, true, 13, 10, false⟩,
        ⟨6049684, 10, 2, 0, false, 12, 7, false⟩,
        ⟨137819368, 5, 8, 0, false, 8, 3, false⟩,
        ⟨326682946, 11, 5, 0, true, 0, 6, false⟩,
        ⟨45939790, 5, 7, 0, true, 9, 3, false⟩] = true := by decide

private theorem clock42Chart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v r m a n j : ℕ} {path : List EarlySignedStep} {finish : ℕ × ℕ}
    (hv : v = r + m * j) (hw : (v + 23212) / 6561 = a + n * j)
    (hc : earlySignedCheck ⟨2 ^ 14 * r, 2 ^ 14 * m⟩ ⟨r, m⟩ 0 finish ⟨a, n⟩ path = true)
    (hraw : 2 ^ 14 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P ((v + 23212) / 6561) ↔ P v := by
  have hprice : (⟨2 ^ 14 * r, 2 ^ 14 * m⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 14 * r + (2 ^ 14 * m) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcmp := earlySignedCheck_sound hp hW hc j hprice hbelow
  change P (a + n * j) ↔ P (r + m * j) at hcmp
  rwa [← hw, ← hv] at hcmp

/-- The failed joins of a shared prefix and middle comparison are repaired
on the other three residues. Each completed chart stays inside the same allowance. -/
theorem triplingClock42_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 9565938 = 5757029) (hraw : 2 ^ 14 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((v + 23212) / 6561) ↔ P v := by
  let k := v / 9565938
  have hv : v = 5757029 + 9565938 * k := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk with h | h | h | h
  · have hbase : v = 5757029 + 38263752 * (k / 4) := by omega
    have hw : (v + 23212) / 6561 = 881 + 5832 * (k / 4) := by omega
    exact clock42Chart hp hW hbase hw clock42ZeroChecked hraw hbelow
  · have hbase : v = 15322967 + 38263752 * (k / 4) := by omega
    have hw : (v + 23212) / 6561 = 2339 + 5832 * (k / 4) := by omega
    exact clock42Chart hp hW hbase hw clock42OneChecked hraw hbelow
  · have hbase : v = 24888905 + 38263752 * (k / 4) := by omega
    have hw : (v + 23212) / 6561 = 3797 + 5832 * (k / 4) := by omega
    exact clock42Chart hp hW hbase hw clock42TwoChecked hraw hbelow
  · have hbase : v = 34454843 + 38263752 * (k / 4) := by omega
    have hw : (v + 23212) / 6561 = 5255 + 5832 * (k / 4) := by omega
    exact clock42Chart hp hW hbase hw clock42ThreeChecked hraw hbelow

theorem triplingAgreement_of_clockFortyTwoReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 42 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 9565938 = 5757029 :=
    triplingUpperCofactorResidue (m := 14) (r := 5757029) (by omega) (by decide)
      hshape hv (by decide)
  have hcmp := triplingClock42_cofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 14 + 28 ≤ 42) hmax hphase hshape) hbelow
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 8) (E := 0) (A := 23212) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, Nat.add_comm 23212 v, show (3 : ℕ) ^ 8 = 6561 by decide] using hcmp

#print axioms triplingClock42_cofactor
#print axioms triplingAgreement_of_clockFortyTwoReturn

end CollatzConjecture
