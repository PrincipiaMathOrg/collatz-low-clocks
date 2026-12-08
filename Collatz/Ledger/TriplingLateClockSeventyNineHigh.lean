import Collatz.Ledger.TriplingPositiveReferenceAlignment

namespace CollatzConjecture

private def seventyNineLowerReference : TriplingPositiveAffineReference :=
  ⟨6, 1, 0, ⟨6, 2, by decide, by decide⟩⟩

private def seventyNineUpperReference : TriplingPositiveAffineReference :=
  ⟨85, 1, 4, ⟨8, 1, by decide, by decide⟩⟩

/-- The clock-79 reference words enter a four-edge positive window at
every binary depth of at least seven. -/
theorem triplingLateClock79_positiveTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b w : ℕ} (hw : 0 < w) (hbits : 2 ^ 7 ∣ w) (hprice : 2 ^ 21 * w ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 6) ↔ P (162 * w + 85) := by
  have h := triplingPositive_alignReferencesAbove hp hcap seventyNineLowerReference seventyNineUpperReference
    (G := 7) (numerator := 2 ^ 21) (denominator := 1)
    (by unfold TriplingPositiveAffineReference.Ready; decide)
    (by unfold TriplingPositiveAffineReference.Ready; decide) (by decide) (by decide)
    hw hbits (by simpa only [one_mul] using hprice) hbelow
  rw [show seventyNineLowerReference.value w = 2 * w + 6 by
    dsimp [TriplingPositiveAffineReference.value, seventyNineLowerReference]; ring,
    show seventyNineUpperReference.value w = 162 * w + 85 by
    dsimp [TriplingPositiveAffineReference.value, seventyNineUpperReference]; ring] at h
  exact h

#print axioms triplingLateClock79_positiveTail

end CollatzConjecture
