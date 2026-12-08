import Collatz.Ledger.TriplingChargedInterval64
import Collatz.Ledger.TriplingSelectiveShallowRank

namespace CollatzConjecture

private theorem chargedInterval_b16 {b : ℕ} (hb : 0 < b) (h16 : 16 ∣ 9 * b - 1) :
    b % 16 = 9 := by
  obtain ⟨j, hj⟩ := h16
  have he : 9 * b = 1 + 16 * j := by omega
  have hm : Nat.ModEq 16 (9 * b) (9 * 9) := by
    change (9 * b) % 16 = (9 * 9) % 16
    rw [he, Nat.add_mod, Nat.mul_mod, show (16 : ℕ) % 16 = 0 by decide, zero_mul] <;> decide
  exact Nat.ModEq.cancel_left_of_coprime (by decide) hm

theorem triplingDepthZeroPhaseTwo_maximalWeight {b : ℕ} (hb : 0 < b) (h16 : 16 ∣ 9 * b - 1) :
    triplingMaximalRaisedWeight b = 1048576 * b := by
  have hmod := chargedInterval_b16 hb h16
  have h4 : b % 4 = 1 := by rw [← Nat.mod_mod_of_dvd b (by decide : 4 ∣ 16), hmod]
  have hlow : (3 * b + 1) % 16 = 12 := by clear * - hmod; omega
  have hdiscount : (3 * b + 1) % 512 ≠ 128 := by
    intro hc
    have hm := Nat.mod_mod_of_dvd (3 * b + 1) (by decide : 16 ∣ 512)
    rw [hc, hlow] at hm
    contradiction
  simp [triplingMaximalRaisedWeight, h4, hdiscount]

theorem triplingDepthZeroPhaseTwo_selectiveWeight {b : ℕ} (hb : 0 < b) (h16 : 16 ∣ 9 * b - 1)
    (h512 : ¬512 ∣ 9 * b - 1) : triplingSelectiveRaisedWeight b = 1048576 * b := by
  have hnot57 : b % 512 ≠ 57 := by
    intro he
    apply h512
    exact ⟨1 + 9 * (b / 512), by clear * - he; omega⟩
  simp [triplingSelectiveRaisedWeight, hnot57, triplingDepthZeroPhaseTwo_maximalWeight hb h16]

theorem triplingAgreement_of_depthZeroPhaseTwoMaximalInterval {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (hb : 0 < b) (h16 : 16 ∣ 9 * b - 1)
    (hbelow : TriplingAgreementBelowWith triplingMaximalRaisedWeight P b) : P b ↔ P (9 * b - 1) := by
  apply triplingAgreement_of_chargedInterval64 hp triplingMaximalRaisedWeight_compatible hb _ hbelow
  rw [triplingDepthZeroPhaseTwo_maximalWeight hb h16]
  exact Nat.mul_le_mul_right _ (by decide)

theorem triplingAgreement_of_depthZeroPhaseTwoSelectiveInterval {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (hb : 0 < b) (h16 : 16 ∣ 9 * b - 1)
    (h512 : ¬512 ∣ 9 * b - 1) (hbelow : TriplingAgreementBelowWith triplingSelectiveRaisedWeight P b) :
    P b ↔ P (9 * b - 1) := by
  apply triplingAgreement_of_chargedInterval64 hp triplingSelectiveRaisedWeight_compatible hb _ hbelow
  rw [triplingDepthZeroPhaseTwo_selectiveWeight hb h16 h512]
  exact Nat.mul_le_mul_right _ (by decide)

private theorem clockFourInterval_smallDivisibility (k : ℕ) :
    16 ∣ 9 * (73 + 288 * k) - 1 := ⟨41 + 162 * k, by omega⟩

private theorem clockFourInterval_largeDivisibility (k : ℕ) :
    ¬512 ∣ 9 * (73 + 288 * k) - 1 := by
  rintro ⟨j, hj⟩
  omega

theorem triplingClockFourDepthZero_maximalWeight (k : ℕ) :
    triplingMaximalRaisedWeight (73 + 288 * k) = 1048576 * (73 + 288 * k) :=
  triplingDepthZeroPhaseTwo_maximalWeight (by omega) (clockFourInterval_smallDivisibility k)

theorem triplingClockFourDepthZero_selectiveWeight (k : ℕ) :
    triplingSelectiveRaisedWeight (73 + 288 * k) = 1048576 * (73 + 288 * k) :=
  triplingDepthZeroPhaseTwo_selectiveWeight (by omega)
    (clockFourInterval_smallDivisibility k) (clockFourInterval_largeDivisibility k)

theorem triplingAgreement_of_clockFourDepthZeroMaximal {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (hbelow : TriplingAgreementBelowWith triplingMaximalRaisedWeight P (73 + 288 * k)) :
    P (73 + 288 * k) ↔ P (9 * (73 + 288 * k) - 1) :=
  triplingAgreement_of_depthZeroPhaseTwoMaximalInterval hp (by omega) (clockFourInterval_smallDivisibility k) hbelow

theorem triplingAgreement_of_clockFourDepthZeroSelective {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (hbelow : TriplingAgreementBelowWith triplingSelectiveRaisedWeight P (73 + 288 * k)) :
    P (73 + 288 * k) ↔ P (9 * (73 + 288 * k) - 1) :=
  triplingAgreement_of_depthZeroPhaseTwoSelectiveInterval hp (by omega)
    (clockFourInterval_smallDivisibility k) (clockFourInterval_largeDivisibility k) hbelow

#print axioms triplingDepthZeroPhaseTwo_maximalWeight
#print axioms triplingDepthZeroPhaseTwo_selectiveWeight
#print axioms triplingAgreement_of_depthZeroPhaseTwoMaximalInterval
#print axioms triplingAgreement_of_depthZeroPhaseTwoSelectiveInterval
#print axioms triplingClockFourDepthZero_maximalWeight
#print axioms triplingClockFourDepthZero_selectiveWeight
#print axioms triplingAgreement_of_clockFourDepthZeroMaximal
#print axioms triplingAgreement_of_clockFourDepthZeroSelective

end CollatzConjecture
