import Collatz.Community.Ledger.CGSevenRowRegimeConsequences

/-! Regime truth table for the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowRegimeConsequences`.  On a seven-row helper
`Discounted` and the strict price comparison have the same
truth value, both hold exactly in the unpaid-row or alien
regime, and exactly one of three truth patterns occurs:
unpaid-row (both strict sides and both single iff statements
hold), quotient-unique with no unpaid-row witness (neither
strict side, both single iff statements hold), or alien with
no unpaid-row witness (both strict sides hold, both single
iff statements fail).  Whether quotient uniqueness holds,
whether an unpaid-row or alien witness is satisfiable, the
necessity projection over all 71 forms, and the unconditional
full two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowRegimeTruthTable
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)

/-- `Discounted` and the strict price comparison agree on a
seven-row helper. -/
theorem discounted_iff_cheaper
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    Discounted c ↔
      weight c < weight (CGRowArithmetic.buyer w) :=
  (CGSevenRowPriceIff.price_iff_of_sevenRow hit).symm

/-- Failure of `Discounted` and failure of the strict price
comparison agree on a seven-row helper. -/
theorem not_discounted_iff_not_cheaper
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ Discounted c) ↔
      ¬ weight c < weight (CGRowArithmetic.buyer w) := by
  rw [discounted_iff_cheaper hit]

/-- Both strict sides hold exactly in the unpaid-row or
alien regime. -/
theorem discounted_and_cheaper_iff_unpaid_or_alien
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ∧
        weight c < weight (CGRowArithmetic.buyer w)) ↔
      CGWitnessSufficiency.UnpaidRow c w ∨
        ∃ h, AlienWitnessOwner h c w := by
  constructor
  · rintro ⟨hdisc, -⟩
    exact
      (CGAlienWitnessCharacterization.discounted_iff_unpaidRow_or_alienWitnessOwner
        hit).1 hdisc
  · intro hregime
    have hdisc : Discounted c :=
      (CGAlienWitnessCharacterization.discounted_iff_unpaidRow_or_alienWitnessOwner
        hit).2 hregime
    exact ⟨hdisc, (discounted_iff_cheaper hit).1 hdisc⟩

/-- Exactly one of the three regime truth patterns occurs
on a seven-row helper. -/
theorem regime_truth_table
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CGWitnessSufficiency.UnpaidRow c w ∧
        Discounted c ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∨
      (QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ Discounted c ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∨
      ((∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        Discounted c ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) := by
  rcases CGSevenRowRegimeClassification.regime_trichotomy hit with
    ⟨hunpaid, -, -⟩ | ⟨⟨hunique, hnotunpaid⟩, -, -⟩ |
      ⟨⟨halien, hnotunpaid⟩, -, -⟩
  · have htwo :=
      CGSevenRowRegimeConsequences.two_iff_of_unpaidRow hit hunpaid
    have hregime :=
      CGSevenRowRegimeClassification.unpaidRow_regime hit hunpaid
    exact Or.inl
      ⟨hunpaid, hregime.1, hregime.2.1, htwo.2, htwo.1⟩
  · have hcons :=
      CGSevenRowRegimeConsequences.quotientUnique_regime_consequences
        hit hunique hnotunpaid
    exact Or.inr (Or.inl
      ⟨hunique, hnotunpaid, hcons.1, hcons.2.1, hcons.2.2.1,
        hcons.2.2.2⟩)
  · have hcons :=
      CGSevenRowRegimeConsequences.alien_regime_consequences
        hit halien hnotunpaid
    exact Or.inr (Or.inr
      ⟨halien, hnotunpaid, hcons.1, hcons.2.1, hcons.2.2.1,
        hcons.2.2.2⟩)

/-- Failure of `Discounted` forces the quotient-unique
regime with no unpaid-row witness. -/
theorem quotientUnique_and_not_unpaid_of_not_discounted
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hnot : ¬ Discounted c) :
    QuotientUnique c ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w :=
  (CGSevenRowRegimeClassification.not_discounted_iff_quotientUnique_and_not_unpaidRow
    hit).1 hnot

/-- `Discounted` together with failure of its single iff
statement forces the alien regime with no unpaid-row
witness. -/
theorem alien_and_not_unpaid_of_discounted_and_not_single_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hdisc : Discounted c)
    (hnotsingle : ¬ (Discounted c ↔
      CGWitnessSufficiency.UnpaidRow c w)) :
    (∃ h, AlienWitnessOwner h c w) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w := by
  have hnotunpaid :
      ¬ CGWitnessSufficiency.UnpaidRow c w :=
    fun hunpaid => hnotsingle ⟨fun _ => hunpaid, fun _ => hdisc⟩
  refine ⟨?_, hnotunpaid⟩
  rcases
      (CGAlienWitnessCharacterization.discounted_iff_unpaidRow_or_alienWitnessOwner
        hit).1 hdisc with hunpaid | halien
  · exact absurd hunpaid hnotunpaid
  · exact halien

#print axioms discounted_iff_cheaper
#print axioms not_discounted_iff_not_cheaper
#print axioms discounted_and_cheaper_iff_unpaid_or_alien
#print axioms regime_truth_table
#print axioms quotientUnique_and_not_unpaid_of_not_discounted
#print axioms alien_and_not_unpaid_of_discounted_and_not_single_iff

end CollatzConjecture.CGSevenRowRegimeTruthTable
