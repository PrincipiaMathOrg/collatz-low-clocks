import Collatz.Community.Ledger.CGSevenRowSingleIffAlien
import Collatz.Community.Ledger.CGAlienWitnessCharacterization

/-! Regime classification for the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowSingleIffAlien`.  On a seven-row helper exactly
one of three regimes holds: an unpaid-row witness exists;
no unpaid-row witness and quotient uniqueness holds; or no
unpaid-row witness and an alien owner exists.  In the first
regime `Discounted` and the price comparison hold and the
single iff statements hold; in the second neither holds and
the single iff statements hold; in the third both hold and
the single iff statements fail.  Whether quotient
uniqueness holds, whether an unpaid-row or alien witness is
satisfiable, the necessity projection over all 71 forms, and
the unconditional full two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowRegimeClassification
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)

/-- The `Discounted` single iff holds exactly when there is
no alien owner or an unpaid-row witness exists. -/
theorem discounted_single_iff_iff_not_alienWitnessOwner_or_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ↔
      (¬ ∃ h, AlienWitnessOwner h c w) ∨
        CGWitnessSufficiency.UnpaidRow c w := by
  rw [CGSevenRowSingleIffAlien.discounted_single_iff_iff_quotientUnique_or_unpaidRow
      hit,
    CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
      hit]

/-- Not `Discounted` is exactly quotient uniqueness with no
unpaid-row witness. -/
theorem not_discounted_iff_quotientUnique_and_not_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ Discounted c ↔
      QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · intro hnot
    refine ⟨?_, ?_⟩
    · exact
        (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
          hit).2
          (fun halien =>
            hnot
              ((CGAlienWitnessCharacterization.discounted_iff_unpaidRow_or_alienWitnessOwner
                hit).2 (Or.inr halien)))
    · exact fun hunpaid =>
        hnot
          ((CGAlienWitnessCharacterization.discounted_iff_unpaidRow_or_alienWitnessOwner
            hit).2 (Or.inl hunpaid))
  · rintro ⟨hunique, hnotunpaid⟩ hdisc
    rcases
        (CGAlienWitnessCharacterization.discounted_iff_unpaidRow_or_alienWitnessOwner
          hit).1 hdisc with hunpaid | halien
    · exact hnotunpaid hunpaid
    · exact
        (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
          hit).1 hunique halien

/-- The price comparison fails exactly under quotient
uniqueness with no unpaid-row witness. -/
theorem not_cheaper_iff_quotientUnique_and_not_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ weight c < weight (CGRowArithmetic.buyer w) ↔
      QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w := by
  rw [← not_discounted_iff_quotientUnique_and_not_unpaidRow hit,
    CGSevenRowPriceIff.price_iff_of_sevenRow hit]

/-- Exactly one of the three regimes holds on a seven-row
helper. -/
theorem regime_trichotomy
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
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
          ¬ CGWitnessSufficiency.UnpaidRow c w)) := by
  by_cases hunpaid : CGWitnessSufficiency.UnpaidRow c w
  · exact Or.inl
      ⟨hunpaid, fun h => h.2 hunpaid, fun h => h.2 hunpaid⟩
  · by_cases halien : ∃ h, AlienWitnessOwner h c w
    · refine Or.inr (Or.inr ⟨⟨halien, hunpaid⟩, hunpaid, ?_⟩)
      rintro ⟨hunique, -⟩
      exact
        (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
          hit).1 hunique halien
    · refine Or.inr (Or.inl ⟨⟨?_, hunpaid⟩, hunpaid, ?_⟩)
      · exact
          (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
            hit).2 halien
      · rintro ⟨halien', -⟩
        exact halien halien'

/-- In the unpaid-row regime, `Discounted`, the price
comparison, and the `Discounted` single iff all hold. -/
theorem unpaidRow_regime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hunpaid : CGWitnessSufficiency.UnpaidRow c w) :
    Discounted c ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) :=
  ⟨(CGAlienWitnessCharacterization.discounted_iff_unpaidRow_or_alienWitnessOwner
      hit).2 (Or.inl hunpaid),
    (CGAlienWitnessCharacterization.cheaper_iff_unpaidRow_or_alienWitnessOwner
      hit).2 (Or.inl hunpaid),
    (discounted_single_iff_iff_not_alienWitnessOwner_or_unpaidRow
      hit).2 (Or.inr hunpaid)⟩

/-- In the quotient-unique regime with no unpaid-row
witness, neither `Discounted` nor the price comparison
holds, and the `Discounted` single iff holds. -/
theorem quotientUnique_regime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hunique : QuotientUnique c)
    (hnotunpaid : ¬ CGWitnessSufficiency.UnpaidRow c w) :
    ¬ Discounted c ∧
      ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
      (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) :=
  ⟨(not_discounted_iff_quotientUnique_and_not_unpaidRow hit).2
      ⟨hunique, hnotunpaid⟩,
    (not_cheaper_iff_quotientUnique_and_not_unpaidRow hit).2
      ⟨hunique, hnotunpaid⟩,
    (CGSevenRowSingleIffAlien.discounted_single_iff_iff_quotientUnique_or_unpaidRow
      hit).2 (Or.inl hunique)⟩

/-- In the alien regime with no unpaid-row witness,
`Discounted` and the price comparison hold and the
`Discounted` single iff fails. -/
theorem alien_regime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (halien : ∃ h, AlienWitnessOwner h c w)
    (hnotunpaid : ¬ CGWitnessSufficiency.UnpaidRow c w) :
    Discounted c ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ¬ (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) :=
  ⟨(CGAlienWitnessCharacterization.discounted_iff_unpaidRow_or_alienWitnessOwner
      hit).2 (Or.inr halien),
    (CGAlienWitnessCharacterization.cheaper_iff_unpaidRow_or_alienWitnessOwner
      hit).2 (Or.inr halien),
    (CGSevenRowSingleIffAlien.not_discounted_single_iff_iff_alienWitnessOwner_and_not_unpaidRow
      hit).2 ⟨halien, hnotunpaid⟩⟩

#print axioms
  discounted_single_iff_iff_not_alienWitnessOwner_or_unpaidRow
#print axioms not_discounted_iff_quotientUnique_and_not_unpaidRow
#print axioms not_cheaper_iff_quotientUnique_and_not_unpaidRow
#print axioms regime_trichotomy
#print axioms unpaidRow_regime
#print axioms quotientUnique_regime
#print axioms alien_regime

end CollatzConjecture.CGSevenRowRegimeClassification
