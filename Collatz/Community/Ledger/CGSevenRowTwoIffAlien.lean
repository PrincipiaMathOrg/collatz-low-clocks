import Collatz.Community.Ledger.CGAlienWitnessUniqueIff

/-! Both seven-row conditional discount iff statements, assembled
for the conditional discount test (notes n-2d3dd0019b,
n-43c0fecfba), continuing `CGAlienWitnessUniqueIff`.  On a
seven-row helper, `Discounted` and the strict Batch price
comparison each hold exactly when an unpaid-row witness or an
alien owner exists, and alien existence is exactly failure of
quotient uniqueness.  Hence each of the two iff statements
(price iff unpaid-row, `Discounted` iff unpaid-row), and
therefore the pair of them, holds exactly when quotient
uniqueness holds or an unpaid-row witness exists, equivalently
when there is no alien owner or an unpaid-row witness exists.
Failure of the pair is exactly an alien owner with no
unpaid-row witness, in which case both strict sides hold.
Whether quotient uniqueness holds, whether an unpaid-row or
alien witness is satisfiable, the necessity projection over
all 71 forms, and the unconditional full two iff statements
remain open. -/
namespace CollatzConjecture.CGSevenRowTwoIffAlien
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)

/-- Both seven-row iff statements together hold exactly when
quotient uniqueness holds or an unpaid-row witness exists. -/
theorem two_iff_iff_quotientUnique_or_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
      (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      QuotientUnique c ∨
        CGWitnessSufficiency.UnpaidRow c w :=
  ⟨fun h =>
      (CGSevenRowIffFailure.discounted_iff_unpaidRow_iff_quotientUnique_or_unpaidRow
        hit).1 h.2,
    fun h =>
      ⟨(CGSevenRowIffFailure.cheaper_iff_unpaidRow_iff_quotientUnique_or_unpaidRow
          hit).2 h,
        (CGSevenRowIffFailure.discounted_iff_unpaidRow_iff_quotientUnique_or_unpaidRow
          hit).2 h⟩⟩

/-- Both seven-row iff statements together hold exactly when
there is no alien owner or an unpaid-row witness exists. -/
theorem two_iff_iff_not_alienWitnessOwner_or_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
      (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      (¬ ∃ h, AlienWitnessOwner h c w) ∨
        CGWitnessSufficiency.UnpaidRow c w := by
  rw [two_iff_iff_quotientUnique_or_unpaidRow hit,
    CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
      hit]

/-- Failure of the pair of seven-row iff statements is exactly
an alien owner with no unpaid-row witness. -/
theorem not_two_iff_iff_alienWitnessOwner_and_not_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ↔
      (∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · intro hfail
    by_cases unpaid : CGWitnessSufficiency.UnpaidRow c w
    · exact absurd
        ((two_iff_iff_quotientUnique_or_unpaidRow hit).2
          (Or.inr unpaid)) hfail
    · refine ⟨?_, unpaid⟩
      by_contra hnone
      exact hfail
        ((two_iff_iff_not_alienWitnessOwner_or_unpaidRow hit).2
          (Or.inl hnone))
  · rintro ⟨⟨h, alien⟩, nunpaid⟩ hpair
    exact nunpaid
      (hpair.2.1
        (CGAlienWitnessCharacterization.discounted_of_alienWitnessOwner
          hit alien))

/-- When the pair of seven-row iff statements fails, both
strict sides hold and no unpaid-row witness exists. -/
theorem discounted_and_cheaper_and_not_unpaidRow_of_not_two_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hfail : ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w))) :
    Discounted c ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w := by
  obtain ⟨⟨h, alien⟩, nunpaid⟩ :=
    (not_two_iff_iff_alienWitnessOwner_and_not_unpaidRow hit).1
      hfail
  exact ⟨CGAlienWitnessCharacterization.discounted_of_alienWitnessOwner
      hit alien,
    CGAlienWitnessCharacterization.cheaper_of_alienWitnessOwner
      hit alien,
    nunpaid⟩

#print axioms two_iff_iff_quotientUnique_or_unpaidRow
#print axioms two_iff_iff_not_alienWitnessOwner_or_unpaidRow
#print axioms not_two_iff_iff_alienWitnessOwner_and_not_unpaidRow
#print axioms
  discounted_and_cheaper_and_not_unpaidRow_of_not_two_iff

end CollatzConjecture.CGSevenRowTwoIffAlien
