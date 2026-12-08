import Collatz.Ledger.TriplingClockTwoThreeMixedContract
import Collatz.Ledger.TriplingContractingComparison

namespace CollatzConjecture

open Function

/-- Mixed labels with enough binary factors contract to the same protected
phase window under the original induction budget. -/
theorem triplingAgreement_of_mixedMinusFourLongBelow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b z : ℕ} (hz : 2 < z) (hdiv : 2 ^ 58 ∣ z - 2) (hbound : z - 2 ≤ 4 * b)
    (hbelow : TriplingAgreementBelowWith W P b) : P z ↔ P (3 * z - 4) := by
  obtain ⟨k, hk⟩ := hdiv
  have hkpos : 0 < k := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, mul_zero] at hk
    omega
  obtain ⟨h, u, hu, hodd⟩ := adaptive_exists_odd_part k hkpos
  let q := 29 + h / 2
  let e := h % 2
  have hq : 29 ≤ q := by dsimp only [q]; omega
  have he : e ≤ 1 := by dsimp only [e]; omega
  have hshape : z - 2 = 4 ^ q * (2 ^ e * u) := by
    rw [hk, hu, ← mul_assoc, ← pow_add,
      show 58 + h = 2 * q + e by dsimp only [q, e]; omega,
      pow_add, pow_mul, ← mul_assoc]
    rfl
  have hprice := triplingMixedMinusFour_proxyBudget hq hodd.pos (hshape ▸ hbound)
  have hpay := triplingAgreement_of_mixedMinusFourFolds hp hW (q := q) (e := e) (u := u)
    (by omega) he hodd hprice hbelow
  dsimp only at hpay
  rw [← hshape, show 2 + (z - 2) = z by omega] at hpay
  exact hpay

/-- The long mixed terminal closes the comparison after any certified
number of ordinary contractions. -/
theorem triplingAgreement_of_contractingMixedLongBelow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b x r k : ℕ} (hx : 0 < x) (hdiv : 8 ^ r ∣ 5 * x - 1)
    (hterminal : triplingContractingStep^[r] x = 4 * k + 3)
    (hlong : 2 ^ 58 ∣ 9 * k + 6) (hbudget : 9 * k + 6 ≤ 4 * b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (9 * x - 1) := by
  apply (triplingAgreement_iff_contractingSteps hp hx hdiv).mpr
  rw [hterminal]
  apply (triplingAgreement_iff_contractingMixedExit hp k).mpr
  have hshift : 9 * k + 8 - 2 = 9 * k + 6 := by clear * - k; omega
  have hz : 2 < 9 * k + 8 := by clear * - k; omega
  exact triplingAgreement_of_mixedMinusFourLongBelow hp hW hz
    (by rwa [hshift]) (by rwa [hshift]) hbelow

def TriplingContractingLongMixedCovered (b x : ℕ) : Prop :=
  ∃ r k : ℕ, 0 < x ∧ 8 ^ r ∣ 5 * x - 1 ∧ triplingContractingStep^[r] x = 4 * k + 3 ∧
    2 ^ 58 ∣ 9 * k + 6 ∧ 9 * k + 6 ≤ 4 * b

theorem triplingAgreement_of_contractingLongMixedCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (h : TriplingContractingLongMixedCovered b x)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (9 * x - 1) := by
  obtain ⟨r, k, hx, hdiv, hterminal, hlong, hbudget⟩ := h
  exact triplingAgreement_of_contractingMixedLongBelow hp hW hx hdiv hterminal hlong hbudget hbelow

#print axioms triplingAgreement_of_mixedMinusFourLongBelow
#print axioms triplingAgreement_of_contractingMixedLongBelow
#print axioms triplingAgreement_of_contractingLongMixedCovered

end CollatzConjecture
