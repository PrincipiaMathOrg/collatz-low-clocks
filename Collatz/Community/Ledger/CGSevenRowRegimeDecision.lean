import Collatz.Community.Ledger.CGSevenRowRegimeTruthTable

/-! Regime decision criteria for the conditional discount
test (notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowRegimeTruthTable`.  On a seven-row helper each
single iff statement holds exactly in the unpaid-row or
quotient-unique regime, the two single iff statements are
equivalent to each other, both fail exactly in the alien
regime with no unpaid-row witness, failure of the strict
price comparison forces the quotient-unique regime, and
the strict price comparison together with failure of its
single iff statement forces the alien regime.  Whether
quotient uniqueness holds, whether an unpaid-row or alien
witness is satisfiable, the necessity projection over all
71 forms, and the unconditional full two iff statements
remain open. -/
namespace CollatzConjecture.CGSevenRowRegimeDecision
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)

/-- The `Discounted` single iff statement holds exactly in
the unpaid-row or quotient-unique regime. -/
theorem discounted_single_iff_iff_unpaid_or_quotientUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      CGWitnessSufficiency.UnpaidRow c w ∨
        QuotientUnique c := by
  constructor
  · intro hsingle
    rcases CGSevenRowRegimeClassification.regime_trichotomy hit with
      ⟨hunpaid, -, -⟩ | ⟨⟨hunique, -⟩, -, -⟩ |
        ⟨⟨halien, hnotunpaid⟩, -, -⟩
    · exact Or.inl hunpaid
    · exact Or.inr hunique
    · exact absurd hsingle
        (CGSevenRowRegimeConsequences.alien_regime_consequences
          hit halien hnotunpaid).2.2.1
  · rintro (hunpaid | hunique)
    · exact
        (CGSevenRowRegimeConsequences.two_iff_of_unpaidRow
          hit hunpaid).2
    · exact
        (CGSevenRowRegimeConsequences.two_iff_of_quotientUnique
          hit hunique).2

/-- The strict-price single iff statement holds exactly in
the unpaid-row or quotient-unique regime. -/
theorem cheaper_single_iff_iff_unpaid_or_quotientUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      CGWitnessSufficiency.UnpaidRow c w ∨
        QuotientUnique c := by
  constructor
  · intro hsingle
    rcases CGSevenRowRegimeClassification.regime_trichotomy hit with
      ⟨hunpaid, -, -⟩ | ⟨⟨hunique, -⟩, -, -⟩ |
        ⟨⟨halien, hnotunpaid⟩, -, -⟩
    · exact Or.inl hunpaid
    · exact Or.inr hunique
    · exact absurd hsingle
        (CGSevenRowRegimeConsequences.alien_regime_consequences
          hit halien hnotunpaid).2.2.2
  · rintro (hunpaid | hunique)
    · exact
        (CGSevenRowRegimeConsequences.two_iff_of_unpaidRow
          hit hunpaid).1
    · exact
        (CGSevenRowRegimeConsequences.two_iff_of_quotientUnique
          hit hunique).1

/-- The two single iff statements are equivalent. -/
theorem discounted_single_iff_iff_cheaper_single_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) := by
  rw [discounted_single_iff_iff_unpaid_or_quotientUnique hit,
    cheaper_single_iff_iff_unpaid_or_quotientUnique hit]

/-- Both single iff statements fail exactly in the alien
regime with no unpaid-row witness. -/
theorem both_single_iff_fail_iff_alien_and_not_unpaid
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ↔
      (∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · rintro ⟨hnotsingle, -⟩
    have hdisc : Discounted c := by
      by_contra hnot
      exact hnotsingle ⟨fun h => absurd h hnot,
        fun hunpaid =>
          (CGSevenRowRegimeClassification.unpaidRow_regime
            hit hunpaid).1⟩
    exact
      CGSevenRowRegimeTruthTable.alien_and_not_unpaid_of_discounted_and_not_single_iff
        hit hdisc hnotsingle
  · rintro ⟨halien, hnotunpaid⟩
    have hcons :=
      CGSevenRowRegimeConsequences.alien_regime_consequences
        hit halien hnotunpaid
    exact ⟨hcons.2.2.1, hcons.2.2.2⟩

/-- Failure of the strict price comparison forces the
quotient-unique regime with no unpaid-row witness. -/
theorem quotientUnique_and_not_unpaid_of_not_cheaper
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hnot : ¬ weight c < weight (CGRowArithmetic.buyer w)) :
    QuotientUnique c ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w := by
  have hnotdisc : ¬ Discounted c := by
    rw [CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]
    exact hnot
  exact
    CGSevenRowRegimeTruthTable.quotientUnique_and_not_unpaid_of_not_discounted
      hit hnotdisc

/-- The strict price comparison together with failure of
its single iff statement forces the alien regime with no
unpaid-row witness. -/
theorem alien_and_not_unpaid_of_cheaper_and_not_single_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hcheaper : weight c < weight (CGRowArithmetic.buyer w))
    (hnotsingle :
      ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w)) :
    (∃ h, AlienWitnessOwner h c w) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w := by
  have hnotunpaid :
      ¬ CGWitnessSufficiency.UnpaidRow c w :=
    fun hunpaid =>
      hnotsingle ⟨fun _ => hunpaid, fun _ => hcheaper⟩
  have hdisc : Discounted c :=
    (CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit).2
      hcheaper
  refine ⟨?_, hnotunpaid⟩
  rcases
      (CGAlienWitnessCharacterization.discounted_iff_unpaidRow_or_alienWitnessOwner
        hit).1 hdisc with hunpaid | halien
  · exact absurd hunpaid hnotunpaid
  · exact halien

#print axioms discounted_single_iff_iff_unpaid_or_quotientUnique
#print axioms cheaper_single_iff_iff_unpaid_or_quotientUnique
#print axioms discounted_single_iff_iff_cheaper_single_iff
#print axioms both_single_iff_fail_iff_alien_and_not_unpaid
#print axioms quotientUnique_and_not_unpaid_of_not_cheaper
#print axioms alien_and_not_unpaid_of_cheaper_and_not_single_iff

end CollatzConjecture.CGSevenRowRegimeDecision
