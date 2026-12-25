import Collatz.Community.Ledger.CGSevenRowTwoIffAlien

/-! Each single seven-row conditional discount iff statement,
for the conditional discount test (notes n-2d3dd0019b,
n-43c0fecfba), continuing `CGSevenRowTwoIffAlien`.  On a
seven-row helper, the price iff unpaid-row statement and the
`Discounted` iff unpaid-row statement are equivalent to each
other and to their conjunction; each holds exactly when
quotient uniqueness holds or an unpaid-row witness exists,
equivalently when there is no alien owner or an unpaid-row
witness exists.  Failure of either single statement is exactly
an alien owner with no unpaid-row witness.  Whether quotient
uniqueness holds, whether an unpaid-row or alien witness is
satisfiable, the necessity projection over all 71 forms, and
the unconditional full two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowSingleIffAlien
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)

/-- The `Discounted` single iff holds exactly when quotient
uniqueness holds or an unpaid-row witness exists. -/
theorem discounted_single_iff_iff_quotientUnique_or_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ↔
      QuotientUnique c ∨
        CGWitnessSufficiency.UnpaidRow c w :=
  CGSevenRowIffFailure.discounted_iff_unpaidRow_iff_quotientUnique_or_unpaidRow
    hit

/-- The price single iff holds exactly when quotient
uniqueness holds or an unpaid-row witness exists. -/
theorem cheaper_single_iff_iff_quotientUnique_or_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      QuotientUnique c ∨
        CGWitnessSufficiency.UnpaidRow c w :=
  CGSevenRowIffFailure.cheaper_iff_unpaidRow_iff_quotientUnique_or_unpaidRow
    hit

/-- The two single iff statements are equivalent. -/
theorem cheaper_single_iff_iff_discounted_single_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) := by
  rw [cheaper_single_iff_iff_quotientUnique_or_unpaidRow hit,
    discounted_single_iff_iff_quotientUnique_or_unpaidRow hit]

/-- Each single iff statement is equivalent to the pair. -/
theorem discounted_single_iff_iff_two_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ↔
      ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) := by
  rw [CGSevenRowTwoIffAlien.two_iff_iff_quotientUnique_or_unpaidRow
      hit,
    discounted_single_iff_iff_quotientUnique_or_unpaidRow hit]

/-- The price single iff holds exactly when there is no alien
owner or an unpaid-row witness exists. -/
theorem cheaper_single_iff_iff_not_alienWitnessOwner_or_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      (¬ ∃ h, AlienWitnessOwner h c w) ∨
        CGWitnessSufficiency.UnpaidRow c w := by
  rw [cheaper_single_iff_iff_quotientUnique_or_unpaidRow hit,
    CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
      hit]

/-- Failure of the `Discounted` single iff is exactly an alien
owner with no unpaid-row witness. -/
theorem not_discounted_single_iff_iff_alienWitnessOwner_and_not_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ↔
      (∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · intro hfail
    by_cases unpaid : CGWitnessSufficiency.UnpaidRow c w
    · exact absurd
        ((discounted_single_iff_iff_quotientUnique_or_unpaidRow
          hit).2 (Or.inr unpaid)) hfail
    · refine ⟨?_, unpaid⟩
      by_contra hnone
      exact hfail
        ((discounted_single_iff_iff_quotientUnique_or_unpaidRow
          hit).2
          (Or.inl
            ((CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
              hit).2 hnone)))
  · rintro ⟨⟨h, alien⟩, nunpaid⟩ hsingle
    exact nunpaid
      (hsingle.1
        (CGAlienWitnessCharacterization.discounted_of_alienWitnessOwner
          hit alien))

/-- Failure of the price single iff is exactly an alien owner
with no unpaid-row witness. -/
theorem not_cheaper_single_iff_iff_alienWitnessOwner_and_not_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ↔
      (∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w := by
  rw [← not_discounted_single_iff_iff_alienWitnessOwner_and_not_unpaidRow
      hit,
    cheaper_single_iff_iff_discounted_single_iff hit]

#print axioms
  discounted_single_iff_iff_quotientUnique_or_unpaidRow
#print axioms cheaper_single_iff_iff_quotientUnique_or_unpaidRow
#print axioms cheaper_single_iff_iff_discounted_single_iff
#print axioms discounted_single_iff_iff_two_iff
#print axioms
  cheaper_single_iff_iff_not_alienWitnessOwner_or_unpaidRow
#print axioms
  not_discounted_single_iff_iff_alienWitnessOwner_and_not_unpaidRow
#print axioms
  not_cheaper_single_iff_iff_alienWitnessOwner_and_not_unpaidRow

end CollatzConjecture.CGSevenRowSingleIffAlien
