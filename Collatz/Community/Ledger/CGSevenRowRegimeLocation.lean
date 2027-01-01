import Collatz.Community.Ledger.CGSevenRowRegimeRecovery
import Collatz.Community.Ledger.CGResidualRowPartition

/-! Regime location for the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowRegimeRecovery` and `CGResidualRowPartition`.
The unpaid-row regime is forced residual.  A collapsed
class is in exactly one of the other two regimes:
quotient-unique with no unpaid-row witness, no discount
and both single iff statements holding; or alien with no
unpaid-row witness, discount and strict price comparison
holding and both single iff statements failing.  A
residual helper satisfies the three-regime trichotomy,
and `Discounted` (or the strict price comparison)
together with its single iff statement is exactly an
unpaid-row witness on a residual helper.  No claim is
made that the quotient-unique or alien regime is
satisfiable on a residual helper.  Whether quotient
uniqueness holds, whether an unpaid-row or alien witness
is satisfiable, the necessity projection over all 71
forms, and the unconditional full two iff statements
remain open. -/
namespace CollatzConjecture.CGSevenRowRegimeLocation
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)

/-- A collapsed class is in exactly one of the
quotient-unique and alien regimes, with the stated
observable consequences in each case. -/
theorem collapsed_regime_dichotomy
    {c w : ℕ} (collapsed : CollapsedClass c w) :
    ((QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ Discounted c ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ ((∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        Discounted c)) ∨
    (((∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        Discounted c ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ (QuotientUnique c ∧ ¬ Discounted c)) := by
  have hit :=
    CGCollapsedClassTwoIff.sevenRow_of_collapsedClass collapsed
  have hnotunpaid :=
    CGCollapsedClassTwoIff.not_unpaidRow_of_collapsedClass
      collapsed
  by_cases hunique : QuotientUnique c
  · have hcons :=
      CGSevenRowRegimeConsequences.quotientUnique_regime_consequences
        hit hunique hnotunpaid
    refine Or.inl ⟨⟨hunique, hnotunpaid, hcons.1, hcons.2.1,
      hcons.2.2.1, hcons.2.2.2⟩, ?_⟩
    rintro ⟨halien, -, -⟩
    exact
      (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
        hit).1 hunique halien
  · have halien : ∃ h, AlienWitnessOwner h c w :=
      by
        by_contra hnoalien
        exact hunique
          ((CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
            hit).2 hnoalien)
    have hcons :=
      CGSevenRowRegimeConsequences.alien_regime_consequences
        hit halien hnotunpaid
    refine Or.inr ⟨⟨halien, hnotunpaid, hcons.1, hcons.2.1,
      hcons.2.2.1, hcons.2.2.2⟩, ?_⟩
    rintro ⟨hunique', -⟩
    exact hunique hunique'

/-- A residual helper is in exactly one of the three
regimes: unpaid-row, quotient-unique with no unpaid-row
witness, or alien with no unpaid-row witness. -/
theorem residual_regime_trichotomy
    {c w : ℕ} (residual : ResidualRow c w) :
    (CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ (QuotientUnique c ∧
          ¬ CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ ((∃ h, AlienWitnessOwner h c w) ∧
          ¬ CGWitnessSufficiency.UnpaidRow c w)) ∨
      ((QuotientUnique c ∧
          ¬ CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ ((∃ h, AlienWitnessOwner h c w) ∧
          ¬ CGWitnessSufficiency.UnpaidRow c w)) ∨
      (((∃ h, AlienWitnessOwner h c w) ∧
          ¬ CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ (QuotientUnique c ∧
          ¬ CGWitnessSufficiency.UnpaidRow c w)) :=
  CGSevenRowRegimeClassification.regime_trichotomy residual.1

/-- `Discounted` together with its single iff statement
is exactly an unpaid-row witness on a residual helper. -/
theorem discounted_and_single_iff_iff_unpaidRow_and_residual
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ↔
      CGWitnessSufficiency.UnpaidRow c w ∧
        ResidualRow c w := by
  constructor
  · intro h
    have hunpaid :=
      (CGSevenRowRegimeRecovery.discounted_and_single_iff_iff_unpaidRow
        hit).1 h
    exact ⟨hunpaid,
      CGResidualRowPartition.residual_of_unpaidRow hunpaid⟩
  · rintro ⟨hunpaid, -⟩
    exact
      (CGSevenRowRegimeRecovery.discounted_and_single_iff_iff_unpaidRow
        hit).2 hunpaid

/-- The strict price comparison together with its single
iff statement is exactly an unpaid-row witness on a
residual helper. -/
theorem cheaper_and_single_iff_iff_unpaidRow_and_residual
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ↔
      CGWitnessSufficiency.UnpaidRow c w ∧
        ResidualRow c w := by
  constructor
  · intro h
    have hunpaid :=
      (CGSevenRowRegimeRecovery.cheaper_and_single_iff_iff_unpaidRow
        hit).1 h
    exact ⟨hunpaid,
      CGResidualRowPartition.residual_of_unpaidRow hunpaid⟩
  · rintro ⟨hunpaid, -⟩
    exact
      (CGSevenRowRegimeRecovery.cheaper_and_single_iff_iff_unpaidRow
        hit).2 hunpaid

/-- On a seven-row helper, the regime location is:
unpaid-row and residual; or quotient-unique with no
unpaid-row witness and collapsed or residual; or alien
with no unpaid-row witness and collapsed or residual. -/
theorem regime_location_trichotomy
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CGWitnessSufficiency.UnpaidRow c w ∧
        ResidualRow c w) ∨
      ((QuotientUnique c ∧
          ¬ CGWitnessSufficiency.UnpaidRow c w) ∧
        (CollapsedClass c w ∨ ResidualRow c w)) ∨
      (((∃ h, AlienWitnessOwner h c w) ∧
          ¬ CGWitnessSufficiency.UnpaidRow c w) ∧
        (CollapsedClass c w ∨ ResidualRow c w)) := by
  have hloc :=
    (CGResidualRowPartition.sevenRow_iff_collapsed_or_residual).1
      hit
  rcases CGSevenRowRegimeClassification.regime_trichotomy hit with
    ⟨hunpaid, -, -⟩ | ⟨hquot, -, -⟩ | ⟨halien, -, -⟩
  · exact Or.inl ⟨hunpaid,
      CGResidualRowPartition.residual_of_unpaidRow hunpaid⟩
  · exact Or.inr (Or.inl ⟨hquot, hloc⟩)
  · exact Or.inr (Or.inr ⟨halien, hloc⟩)

/-- A collapsed helper has no unpaid-row witness and is
not residual. -/
theorem collapsed_not_unpaidRow_and_not_residual
    {c w : ℕ} (collapsed : CollapsedClass c w) :
    ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ ResidualRow c w :=
  ⟨CGCollapsedClassTwoIff.not_unpaidRow_of_collapsedClass
      collapsed,
    fun residual =>
      CGResidualRowPartition.not_collapsed_and_residual
        collapsed residual⟩

#print axioms collapsed_regime_dichotomy
#print axioms residual_regime_trichotomy
#print axioms
  discounted_and_single_iff_iff_unpaidRow_and_residual
#print axioms
  cheaper_and_single_iff_iff_unpaidRow_and_residual
#print axioms regime_location_trichotomy
#print axioms collapsed_not_unpaidRow_and_not_residual

end CollatzConjecture.CGSevenRowRegimeLocation
