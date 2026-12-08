import Collatz.Ledger.TriplingClockFiftyNineReturn
import Collatz.Ledger.TriplingClockFortyOnePrefix

namespace CollatzConjecture

set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

private theorem clock41ZeroChecked :
    earlySignedCheck ⟨2 ^ 13 * 6731089, 2 ^ 13 * 38263752⟩ ⟨6731089, 38263752⟩
      0 (6, 0) ⟨1216, 6912⟩
      [⟨131301, 10, 0, 4, false, 0, 2, true⟩,
        ⟨262521, 11, 0, 4, false, 2, 3, true⟩,
        ⟨8404374, 16, 0, 1, false, 9, 14, false⟩,
        ⟨113459050, 15, 3, 0, false, 5, 4, false⟩,
        ⟨10636786, 10, 4, 0, true, 15, 10, false⟩,
        ⟨28364770, 13, 3, 0, true, 7, 10, false⟩,
        ⟨1329598, 7, 4, 0, false, 8, 2, false⟩,
        ⟨15955174, 9, 5, 0, false, 0, 2, false⟩] = true := by decide

private theorem clock41OneChecked :
    earlySignedCheck ⟨2 ^ 13 * 16297027, 2 ^ 13 * 38263752⟩ ⟨16297027, 38263752⟩
      0 (6, 0) ⟨2944, 6912⟩
      [⟨317925, 10, 0, 4, false, 0, 2, true⟩,
        ⟨635769, 11, 0, 4, false, 2, 3, true⟩,
        ⟨20348310, 16, 0, 1, false, 9, 14, false⟩,
        ⟨274702186, 15, 3, 0, false, 5, 4, false⟩,
        ⟨347669956, 9, 7, 0, true, 14, 8, false⟩,
        ⟨38629990, 9, 5, 0, false, 9, 9, false⟩] = true := by decide

private theorem clock41TwoChecked :
    earlySignedCheck ⟨2 ^ 13 * 25862965, 2 ^ 13 * 38263752⟩ ⟨25862965, 38263752⟩
      0 (6, 0) ⟨4672, 6912⟩
      [⟨126144, 8, 0, 3, false, 0, 0, true⟩,
        ⟨1009017, 11, 0, 4, false, 8, 11, true⟩,
        ⟨32292246, 16, 0, 1, false, 9, 14, false⟩,
        ⟨435945322, 15, 3, 0, false, 5, 4, false⟩,
        ⟨61304806, 9, 5, 0, false, 15, 9, false⟩] = true := by decide

private theorem clock41ThreeChecked :
    earlySignedCheck ⟨2 ^ 13 * 35428903, 2 ^ 13 * 38263752⟩ ⟨35428903, 38263752⟩
      0 (6, 0) ⟨6400, 6912⟩
      [⟨691173, 10, 0, 4, false, 0, 2, true⟩,
        ⟨1382265, 11, 0, 4, false, 2, 3, true⟩,
        ⟨44236182, 16, 0, 1, false, 9, 14, false⟩,
        ⟨149297122, 13, 3, 0, true, 13, 10, false⟩,
        ⟨6998302, 7, 4, 0, false, 8, 2, false⟩,
        ⟨83979622, 9, 5, 0, false, 0, 2, false⟩] = true := by decide

private theorem clock41Chart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v k r m a n j : ℕ} {path : List EarlySignedStep} {finish : ℕ × ℕ}
    (hv : v = r + m * j) (hw : 1216 + 1728 * k = a + n * j)
    (hc : earlySignedCheck ⟨2 ^ 13 * r, 2 ^ 13 * m⟩ ⟨r, m⟩ 0 finish ⟨a, n⟩ path = true)
    (hraw : 2 ^ 13 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (1216 + 1728 * k) ↔ P v := by
  have hprice : (⟨2 ^ 13 * r, 2 ^ 13 * m⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 13 * r + (2 ^ 13 * m) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcmp := earlySignedCheck_sound hp hW hc j hprice hbelow
  change P (a + n * j) ↔ P (r + m * j) at hcmp
  rwa [← hw, ← hv] at hcmp

/-- The common binary-scaled landing has a checked return on every residue of k. -/
theorem triplingClock41_tail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v k : ℕ} (hv : v = 6731089 + 9565938 * k) (hraw : 2 ^ 13 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (1216 + 1728 * k) ↔ P v := by
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk with h | h | h | h
  · have hbase : v = 6731089 + 38263752 * (k / 4) := by omega
    have hstart : 1216 + 1728 * k = 1216 + 6912 * (k / 4) := by omega
    exact clock41Chart hp hW hbase hstart clock41ZeroChecked hraw hbelow
  · have hbase : v = 16297027 + 38263752 * (k / 4) := by omega
    have hstart : 1216 + 1728 * k = 2944 + 6912 * (k / 4) := by omega
    exact clock41Chart hp hW hbase hstart clock41OneChecked hraw hbelow
  · have hbase : v = 25862965 + 38263752 * (k / 4) := by omega
    have hstart : 1216 + 1728 * k = 4672 + 6912 * (k / 4) := by omega
    exact clock41Chart hp hW hbase hstart clock41TwoChecked hraw hbelow
  · have hbase : v = 35428903 + 38263752 * (k / 4) := by omega
    have hstart : 1216 + 1728 * k = 6400 + 6912 * (k / 4) := by omega
    exact clock41Chart hp hW hbase hstart clock41ThreeChecked hraw hbelow

/-- At clock 41, the next ternary digit forces the common prefix over all four
binary chart residues. -/
theorem triplingClock41_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 28697814 = 6731089) (hraw : 2 ^ 13 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((v + 39863) / 19683) ↔ P v := by
  let t := v / 28697814
  have hv : v = 6731089 + 28697814 * t := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  have hr : v = 6731089 + 9565938 * (3 * t) := by omega
  have hstart : 1216 + 1728 * (3 * t) = 1216 + 5184 * t := by omega
  have hprice : 2 ^ 13 * (6731089 + 28697814 * t) ≤ b := by rwa [← hv]
  have hprefix := triplingAgreement_of_clockFortyOnePrefix hp hW (t := t) hprice hbelow
  have htail := triplingClock41_tail hp hW hr hraw hbelow
  rw [hstart] at htail
  rw [← hv] at hprefix
  exact hprefix.trans htail

theorem triplingAgreement_of_clockFortyOneReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 41 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 28697814 = 6731089 :=
    triplingUpperCofactorResidue (m := 15) (r := 6731089) (by omega) (by decide)
      hshape hv (by decide)
  have hcmp := triplingClock41_cofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 13 + 28 ≤ 41) hmax hphase hshape) hbelow
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 9) (E := 0) (A := 39863) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, Nat.add_comm 39863 v, show (3 : ℕ) ^ 9 = 19683 by decide] using hcmp

#print axioms triplingClock41_tail
#print axioms triplingClock41_cofactor
#print axioms triplingAgreement_of_clockFortyOneReturn

end CollatzConjecture

