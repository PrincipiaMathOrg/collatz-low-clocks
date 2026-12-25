import Collatz.Community.Ledger.CGSevenRowRegimeLocation
import Collatz.Community.Ledger.CGSevenRowRegimeConsequences

/-! Observable trichotomy for the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowRegimeLocation` and
`CGSevenRowRegimeConsequences`.  On a seven-row helper
exactly one of three observable regimes holds: unpaid-row,
residual, discounted and cheaper with both single iff
statements; quotient-unique, no unpaid-row witness, not
discounted and not cheaper with both single iff statements;
or alien, no unpaid-row witness, discounted and cheaper
with both single iff statements failing.  The last two
regimes are collapsed or residual, with no satisfiability
claim.  The regime is also recovered from observables
alone: discounted with its single iff, not discounted, or
discounted without its single iff.  Whether quotient
uniqueness holds, whether an unpaid-row or alien witness
is satisfiable, the necessity projection over all 71
forms, and the unconditional full two iff statements
remain open. -/
namespace CollatzConjecture.CGSevenRowObservableTrichotomy
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)

/-- Exactly one observable regime holds on a seven-row
helper, with location and single-iff status in each case. -/
theorem observable_trichotomy
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((CGWitnessSufficiency.UnpaidRow c w ∧
        ResidualRow c w ∧ Discounted c ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ (QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) ∧
      ¬ ((∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w)) ∨
    (((QuotientUnique c ∧
          ¬ CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ Discounted c ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (CollapsedClass c w ∨ ResidualRow c w)) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ ((∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w)) ∨
    ((((∃ h, AlienWitnessOwner h c w) ∧
          ¬ CGWitnessSufficiency.UnpaidRow c w) ∧
        Discounted c ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (CollapsedClass c w ∨ ResidualRow c w)) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ (QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w)) := by
  have hloc :=
    (CGResidualRowPartition.sevenRow_iff_collapsed_or_residual).1
      hit
  rcases CGSevenRowRegimeClassification.regime_trichotomy hit with
    ⟨hunpaid, hnotquot, hnotalien⟩ |
    ⟨hquot, hnotunpaid, hnotalien⟩ |
    ⟨halien, hnotunpaid, hnotquot⟩
  · have htwo :=
      CGSevenRowRegimeConsequences.two_iff_of_unpaidRow
        hit hunpaid
    exact Or.inl ⟨⟨hunpaid,
      CGResidualRowPartition.residual_of_unpaidRow hunpaid,
      CGWitnessSufficiency.discounted_of_unpaidRow hunpaid,
      CGWitnessSufficiency.cheaper_of_unpaidRow hunpaid,
      htwo.2, htwo.1⟩, hnotquot, hnotalien⟩
  · have hcons :=
      CGSevenRowRegimeConsequences.quotientUnique_regime_consequences
        hit hquot.1 hquot.2
    exact Or.inr (Or.inl ⟨⟨hquot, hcons.1, hcons.2.1,
      hcons.2.2.1, hcons.2.2.2, hloc⟩, hnotunpaid,
      hnotalien⟩)
  · have hcons :=
      CGSevenRowRegimeConsequences.alien_regime_consequences
        hit halien.1 halien.2
    exact Or.inr (Or.inr ⟨⟨halien, hcons.1, hcons.2.1,
      hcons.2.2.1, hcons.2.2.2, hloc⟩, hnotunpaid,
      hnotquot⟩)

/-- The unpaid-row regime is exactly discounted together
with its single iff statement. -/
theorem unpaidRow_regime_iff_discounted_and_single_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CGWitnessSufficiency.UnpaidRow c w ↔
      Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) :=
  (CGSevenRowRegimeRecovery.discounted_and_single_iff_iff_unpaidRow
    hit).symm

/-- The quotient-unique regime is exactly not discounted. -/
theorem quotientUnique_regime_iff_not_discounted
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) ↔
      ¬ Discounted c :=
  (CGSevenRowRegimeClassification.not_discounted_iff_quotientUnique_and_not_unpaidRow
    hit).symm

/-- The alien regime is exactly discounted without its
single iff statement. -/
theorem alien_regime_iff_discounted_and_not_single_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) ↔
      Discounted c ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) :=
  (CGSevenRowRegimeRecovery.discounted_and_not_single_iff_iff_alien_and_not_unpaid
    hit).symm

/-- A collapsed helper is in the quotient-unique or the
alien observable regime, never the unpaid-row regime. -/
theorem collapsed_observable_dichotomy
    {c w : ℕ} (collapsed : CollapsedClass c w) :
    (¬ Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∨
      (Discounted c ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) := by
  have hit :=
    CGCollapsedClassTwoIff.sevenRow_of_collapsedClass collapsed
  rcases observable_trichotomy hit with
    ⟨⟨hunpaid, -, -, -, -, -⟩, -, -⟩ |
    ⟨⟨-, hnotdisc, -, hsingle, -, -⟩, -, -⟩ |
    ⟨⟨-, hdisc, -, hnotsingle, -, -⟩, -, -⟩
  · exact absurd hunpaid
      (CGCollapsedClassTwoIff.not_unpaidRow_of_collapsedClass
        collapsed)
  · exact Or.inl ⟨hnotdisc, hsingle⟩
  · exact Or.inr ⟨hdisc, hnotsingle⟩

#print axioms observable_trichotomy
#print axioms unpaidRow_regime_iff_discounted_and_single_iff
#print axioms quotientUnique_regime_iff_not_discounted
#print axioms alien_regime_iff_discounted_and_not_single_iff
#print axioms collapsed_observable_dichotomy

end CollatzConjecture.CGSevenRowObservableTrichotomy
