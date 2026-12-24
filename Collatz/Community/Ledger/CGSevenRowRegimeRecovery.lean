import Collatz.Community.Ledger.CGSevenRowRegimeDecision

/-! Regime recovery for the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowRegimeDecision`.  On a seven-row helper the
regime is recovered from observable pairs: `Discounted`
(or the strict price comparison) together with quotient
uniqueness is exactly an unpaid-row witness with quotient
uniqueness; either strict side together with its single
iff statement is exactly an unpaid-row witness; either
strict side together with failure of its single iff
statement is exactly the alien regime with no unpaid-row
witness; and failure of either strict side together with
its single iff statement is exactly quotient uniqueness
with no unpaid-row witness.  Whether quotient uniqueness
holds, whether an unpaid-row or alien witness is
satisfiable, the necessity projection over all 71 forms,
and the unconditional full two iff statements remain
open. -/
namespace CollatzConjecture.CGSevenRowRegimeRecovery
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)

/-- `Discounted` with quotient uniqueness is exactly an
unpaid-row witness with quotient uniqueness. -/
theorem discounted_and_quotientUnique_iff_unpaidRow_and_quotientUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ∧ QuotientUnique c) ↔
      CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c := by
  constructor
  · rintro ⟨hdisc, hunique⟩
    refine ⟨?_, hunique⟩
    rcases
        (CGAlienWitnessCharacterization.discounted_iff_unpaidRow_or_alienWitnessOwner
          hit).1 hdisc with hunpaid | halien
    · exact hunpaid
    · exact absurd halien
        ((CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
          hit).1 hunique)
  · rintro ⟨hunpaid, hunique⟩
    exact ⟨(CGSevenRowRegimeClassification.unpaidRow_regime
        hit hunpaid).1, hunique⟩

/-- The strict price comparison with quotient uniqueness
is exactly an unpaid-row witness with quotient
uniqueness. -/
theorem cheaper_and_quotientUnique_iff_unpaidRow_and_quotientUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ∧
        QuotientUnique c) ↔
      CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c := by
  constructor
  · rintro ⟨hcheaper, hunique⟩
    refine ⟨?_, hunique⟩
    rcases
        (CGAlienWitnessCharacterization.cheaper_iff_unpaidRow_or_alienWitnessOwner
          hit).1 hcheaper with hunpaid | halien
    · exact hunpaid
    · exact absurd halien
        ((CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
          hit).1 hunique)
  · rintro ⟨hunpaid, hunique⟩
    exact ⟨(CGSevenRowRegimeClassification.unpaidRow_regime
        hit hunpaid).2.1, hunique⟩

/-- `Discounted` together with its single iff statement
is exactly an unpaid-row witness. -/
theorem discounted_and_single_iff_iff_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ↔
      CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · rintro ⟨hdisc, hsingle⟩
    exact hsingle.1 hdisc
  · intro hunpaid
    have hregime :=
      CGSevenRowRegimeClassification.unpaidRow_regime
        hit hunpaid
    exact ⟨hregime.1, hregime.2.2⟩

/-- The strict price comparison together with its single
iff statement is exactly an unpaid-row witness. -/
theorem cheaper_and_single_iff_iff_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ↔
      CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · rintro ⟨hcheaper, hsingle⟩
    exact hsingle.1 hcheaper
  · intro hunpaid
    have htwo :=
      CGSevenRowRegimeConsequences.two_iff_of_unpaidRow
        hit hunpaid
    exact ⟨(CGSevenRowRegimeClassification.unpaidRow_regime
        hit hunpaid).2.1, htwo.1⟩

/-- `Discounted` together with failure of its single iff
statement is exactly the alien regime with no unpaid-row
witness. -/
theorem discounted_and_not_single_iff_iff_alien_and_not_unpaid
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ↔
      (∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · rintro ⟨hdisc, hnotsingle⟩
    exact
      CGSevenRowRegimeTruthTable.alien_and_not_unpaid_of_discounted_and_not_single_iff
        hit hdisc hnotsingle
  · rintro ⟨halien, hnotunpaid⟩
    have hcons :=
      CGSevenRowRegimeConsequences.alien_regime_consequences
        hit halien hnotunpaid
    exact ⟨hcons.1, hcons.2.2.1⟩

/-- The strict price comparison together with failure of
its single iff statement is exactly the alien regime
with no unpaid-row witness. -/
theorem cheaper_and_not_single_iff_iff_alien_and_not_unpaid
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ↔
      (∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · rintro ⟨hcheaper, hnotsingle⟩
    exact
      CGSevenRowRegimeDecision.alien_and_not_unpaid_of_cheaper_and_not_single_iff
        hit hcheaper hnotsingle
  · rintro ⟨halien, hnotunpaid⟩
    have hcons :=
      CGSevenRowRegimeConsequences.alien_regime_consequences
        hit halien hnotunpaid
    exact ⟨hcons.2.1, hcons.2.2.2⟩

/-- Failure of `Discounted` together with its single iff
statement is exactly quotient uniqueness with no
unpaid-row witness. -/
theorem not_discounted_and_single_iff_iff_quotientUnique_and_not_unpaid
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((¬ Discounted c) ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ↔
      QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · rintro ⟨hnot, -⟩
    exact
      (CGSevenRowRegimeClassification.not_discounted_iff_quotientUnique_and_not_unpaidRow
        hit).1 hnot
  · rintro ⟨hunique, hnotunpaid⟩
    have hregime :=
      CGSevenRowRegimeClassification.quotientUnique_regime
        hit hunique hnotunpaid
    exact ⟨hregime.1, hregime.2.2⟩

/-- Failure of the strict price comparison together with
its single iff statement is exactly quotient uniqueness
with no unpaid-row witness. -/
theorem not_cheaper_and_single_iff_iff_quotientUnique_and_not_unpaid
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((¬ weight c < weight (CGRowArithmetic.buyer w)) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ↔
      QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · rintro ⟨hnot, -⟩
    exact
      CGSevenRowRegimeDecision.quotientUnique_and_not_unpaid_of_not_cheaper
        hit hnot
  · rintro ⟨hunique, hnotunpaid⟩
    have hcons :=
      CGSevenRowRegimeConsequences.quotientUnique_regime_consequences
        hit hunique hnotunpaid
    exact ⟨hcons.2.1, hcons.2.2.2⟩

#print axioms
  discounted_and_quotientUnique_iff_unpaidRow_and_quotientUnique
#print axioms
  cheaper_and_quotientUnique_iff_unpaidRow_and_quotientUnique
#print axioms discounted_and_single_iff_iff_unpaidRow
#print axioms cheaper_and_single_iff_iff_unpaidRow
#print axioms
  discounted_and_not_single_iff_iff_alien_and_not_unpaid
#print axioms
  cheaper_and_not_single_iff_iff_alien_and_not_unpaid
#print axioms
  not_discounted_and_single_iff_iff_quotientUnique_and_not_unpaid
#print axioms
  not_cheaper_and_single_iff_iff_quotientUnique_and_not_unpaid

end CollatzConjecture.CGSevenRowRegimeRecovery
