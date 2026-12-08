import Collatz.Ledger.TriplingPositiveReferenceAlignment

namespace CollatzConjecture

open Function

private def eightyOneLowerReference : TriplingPositiveAffineReference :=
  ⟨4, 1, 2, ⟨2, 0, by decide, by decide⟩⟩

private def eightyOneUpperReference : TriplingPositiveAffineReference :=
  ⟨1, 1, 5, ⟨0, 0, by decide, by decide⟩⟩

/-- The nine in the clock-81 cofactor supplies the two ternary powers
needed to enter the shared positive window at binary depth three. -/
theorem triplingLateClock81_positiveTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b w : ℕ} (hw : 0 < w) (h9 : 9 ∣ w) (h8 : 8 ∣ w) (hprice : 2 ^ 25 * w ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 4) ↔ P (54 * w + 1) := by
  obtain ⟨u, hu⟩ := h9
  have huPos : 0 < u := by omega
  have huBits : 2 ^ 3 ∣ u := by
    apply Nat.dvd_of_mod_eq_zero
    have hm : w % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
    change u % 8 = 0
    omega
  have huPrice : 2 ^ 28 * u ≤ 1 * W b := by
    have hscale : 2 ^ 28 * u ≤ 2 ^ 25 * w := by omega
    exact hscale.trans (by simpa only [one_mul] using hprice)
  have h := triplingPositive_alignReferencesAbove hp hcap eightyOneLowerReference eightyOneUpperReference
    (G := 3) (numerator := 2 ^ 28) (denominator := 1)
    (by unfold TriplingPositiveAffineReference.Ready; decide)
    (by unfold TriplingPositiveAffineReference.Ready; decide) (by decide) (by decide)
    huPos huBits huPrice hbelow
  rw [show eightyOneLowerReference.value u = 2 * w + 4 by
    rw [hu]; dsimp [TriplingPositiveAffineReference.value, eightyOneLowerReference]; ring,
    show eightyOneUpperReference.value u = 54 * w + 1 by
    rw [hu]; dsimp [TriplingPositiveAffineReference.value, eightyOneUpperReference]; ring] at h
  exact h

private def eightyLowerReference : TriplingPositiveAffineReference :=
  ⟨9, 1, 0, ⟨13, 6, by decide, by decide⟩⟩

private def eightyUpperReference : TriplingPositiveAffineReference :=
  ⟨29, 1, 3, ⟨13, 5, by decide, by decide⟩⟩

/-- At clock 80 both reference orbits reach one on the same clock,
giving a four-edge positive window from binary depth twelve onward. -/
theorem triplingLateClock80_positiveTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b w : ℕ} (hw : 0 < w) (hbits : 2 ^ 12 ∣ w) (hprice : 2 ^ 21 * w ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 9) ↔ P (54 * w + 29) := by
  have h := triplingPositive_alignReferencesAbove hp hcap eightyLowerReference eightyUpperReference
    (G := 12) (numerator := 2 ^ 21) (denominator := 1)
    (by unfold TriplingPositiveAffineReference.Ready; decide)
    (by unfold TriplingPositiveAffineReference.Ready; decide) (by decide) (by decide)
    hw hbits (by simpa only [one_mul] using hprice) hbelow
  rw [show eightyLowerReference.value w = 2 * w + 9 by
    dsimp [TriplingPositiveAffineReference.value, eightyLowerReference]; ring,
    show eightyUpperReference.value w = 54 * w + 29 by
    dsimp [TriplingPositiveAffineReference.value, eightyUpperReference]; ring] at h
  exact h

#print axioms triplingLateClock81_positiveTail
#print axioms triplingLateClock80_positiveTail

end CollatzConjecture
