import Collatz.Community.Ledger.CGSevenRowRegimeClassification
import Collatz.Community.Ledger.CGSevenRowTwoIffAlien

/-! Regime consequences for the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowRegimeClassification`.  On a seven-row helper,
`Discounted` with no unpaid-row witness, and likewise the
strict price comparison with no unpaid-row witness, hold
exactly in the alien regime.  The pair of iff statements
holds in the unpaid-row regime and in the quotient-unique
regime with no unpaid-row witness, and fails in the alien
regime with no unpaid-row witness, where both strict sides
hold and both single iff statements fail.  Whether quotient
uniqueness holds, whether an unpaid-row or alien witness is
satisfiable, the necessity projection over all 71 forms, and
the unconditional full two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowRegimeConsequences
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)

/-- `Discounted` with no unpaid-row witness is exactly the
alien regime. -/
theorem discounted_and_not_unpaidRow_iff_alien
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) ↔
      (∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · rintro ⟨hdisc, hnotunpaid⟩
    refine ⟨?_, hnotunpaid⟩
    rcases
        (CGAlienWitnessCharacterization.discounted_iff_unpaidRow_or_alienWitnessOwner
          hit).1 hdisc with hunpaid | halien
    · exact absurd hunpaid hnotunpaid
    · exact halien
  · rintro ⟨⟨h, halien⟩, hnotunpaid⟩
    exact ⟨CGAlienWitnessCharacterization.discounted_of_alienWitnessOwner
        hit halien, hnotunpaid⟩

/-- The strict price comparison with no unpaid-row witness
is exactly the alien regime. -/
theorem cheaper_and_not_unpaidRow_iff_alien
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) ↔
      (∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · rintro ⟨hcheap, hnotunpaid⟩
    refine ⟨?_, hnotunpaid⟩
    rcases
        (CGAlienWitnessCharacterization.cheaper_iff_unpaidRow_or_alienWitnessOwner
          hit).1 hcheap with hunpaid | halien
    · exact absurd hunpaid hnotunpaid
    · exact halien
  · rintro ⟨⟨h, halien⟩, hnotunpaid⟩
    exact ⟨CGAlienWitnessCharacterization.cheaper_of_alienWitnessOwner
        hit halien, hnotunpaid⟩

/-- In the unpaid-row regime both iff statements hold. -/
theorem two_iff_of_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hunpaid : CGWitnessSufficiency.UnpaidRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
      (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) :=
  (CGSevenRowTwoIffAlien.two_iff_iff_quotientUnique_or_unpaidRow
    hit).2 (Or.inr hunpaid)

/-- In the quotient-unique regime both iff statements
hold. -/
theorem two_iff_of_quotientUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hunique : QuotientUnique c) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
      (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) :=
  (CGSevenRowTwoIffAlien.two_iff_iff_quotientUnique_or_unpaidRow
    hit).2 (Or.inl hunique)

/-- With no alien owner both iff statements hold. -/
theorem two_iff_of_not_alienWitnessOwner
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hnone : ¬ ∃ h, AlienWitnessOwner h c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
      (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) :=
  (CGSevenRowTwoIffAlien.two_iff_iff_not_alienWitnessOwner_or_unpaidRow
    hit).2 (Or.inl hnone)

/-- In the alien regime with no unpaid-row witness, both
strict sides hold and both single iff statements fail. -/
theorem alien_regime_consequences
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (halien : ∃ h, AlienWitnessOwner h c w)
    (hnotunpaid : ¬ CGWitnessSufficiency.UnpaidRow c w) :
    Discounted c ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  obtain ⟨h, halien'⟩ := halien
  exact ⟨CGAlienWitnessCharacterization.discounted_of_alienWitnessOwner
        hit halien',
      CGAlienWitnessCharacterization.cheaper_of_alienWitnessOwner
        hit halien',
      (CGSevenRowSingleIffAlien.not_discounted_single_iff_iff_alienWitnessOwner_and_not_unpaidRow
        hit).2 ⟨⟨h, halien'⟩, hnotunpaid⟩,
      (CGSevenRowSingleIffAlien.not_cheaper_single_iff_iff_alienWitnessOwner_and_not_unpaidRow
        hit).2 ⟨⟨h, halien'⟩, hnotunpaid⟩⟩

/-- In the quotient-unique regime with no unpaid-row
witness, neither strict side holds and both single iff
statements hold. -/
theorem quotientUnique_regime_consequences
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hunique : QuotientUnique c)
    (hnotunpaid : ¬ CGWitnessSufficiency.UnpaidRow c w) :
    ¬ Discounted c ∧
      ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
      (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) :=
  ⟨(CGSevenRowRegimeClassification.not_discounted_iff_quotientUnique_and_not_unpaidRow
        hit).2 ⟨hunique, hnotunpaid⟩,
    (CGSevenRowRegimeClassification.not_cheaper_iff_quotientUnique_and_not_unpaidRow
        hit).2 ⟨hunique, hnotunpaid⟩,
    (two_iff_of_quotientUnique hit hunique).2,
    (two_iff_of_quotientUnique hit hunique).1⟩

#print axioms discounted_and_not_unpaidRow_iff_alien
#print axioms cheaper_and_not_unpaidRow_iff_alien
#print axioms two_iff_of_unpaidRow
#print axioms two_iff_of_quotientUnique
#print axioms two_iff_of_not_alienWitnessOwner
#print axioms alien_regime_consequences
#print axioms quotientUnique_regime_consequences

end CollatzConjecture.CGSevenRowRegimeConsequences
