import Collatz.Community.Ledger.TriplingAlternative235DirectReturns

namespace CollatzConjecture.TriplingAlternative235CrossReuse
open private check leaf_sound
  from Collatz.Community.Ledger.TriplingAlternative235CoveredRank

private theorem cell402 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (below : TriplingAgreementBelowWith TriplingAlternative235CoveredRank.W P
      (568 + 576 * (186931 + 1679616 * t))) :
    P (568 + 576 * (186931 + 1679616 * t)) ↔
      P (9 * (568 + 576 * (186931 + 1679616 * t)) - 1) := by
  exact leaf_sound hp 186931 1679616
    445455724571617711615582649769 1262732261178634987984378295380 t
    (by decide +kernel) below

theorem agreement_iff_remaining {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ b : ℕ, 0 < b → b % 9 = 1 → (P b ↔ P (9 * b - 1))) ↔
      (∀ k : ℕ, TriplingAgreementBelowWith TriplingAlternative235CoveredRank.W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
      (∀ k : ℕ, ¬ TriplingAlternative235DirectReturns.Covered235 k → k % 1679616 ≠ 186931 →
        TriplingAgreementBelowWith TriplingAlternative235CoveredRank.W P (568 + 576 * k) →
        (P (568 + 576 * k) ↔ P (9 * (568 + 576 * k) - 1))) ∧
      (∀ i : ℕ, TriplingAgreementBelowWith TriplingAlternative235CoveredRank.W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) := by
  constructor
  · intro all
    refine ⟨?_, ?_, ?_⟩
    · intro k _; exact all _ (by omega) (by omega)
    · intro k _ _ _; exact all _ (by omega) (by omega)
    · intro i _; exact all _ (by omega) (by omega)
  · rintro ⟨row224, row235, row303⟩
    apply (TriplingAlternative235DirectReturns.agreement_iff_remaining hp).2
    refine ⟨row224, ?_, row303⟩
    intro k uncovered below
    by_cases hc : k % 1679616 = 186931
    · have key : k = 186931 + 1679616 * (k / 1679616) := by omega
      rw [key] at below ⊢
      exact cell402 hp (k / 1679616) below
    · exact row235 k uncovered hc below

#print axioms agreement_iff_remaining
end CollatzConjecture.TriplingAlternative235CrossReuse
