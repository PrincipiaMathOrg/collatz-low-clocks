import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery
import Collatz.Community.Ledger.CGAlienWitnessUniqueIff
import Collatz.Community.Ledger.CGSevenRowSixRegimeSplit

/-! Owner-Paid, cheaper, two-iff, unpaid-row,
Discounted, discounted single-iff, cheaper
single-iff and alien-witness-owner signature
recovery for the six regimes of the conditional
discount test (notes n-2d3dd0019b,
n-43c0fecfba), continuing
`CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery`,
`CGAlienWitnessUniqueIff` and
`CGSevenRowSixRegimeSplit`.  On a seven-row
helper each of the six regimes is recovered from
its signature: location (collapsed or residual),
row-owner Paid status, strict price advantage
status, whether both single iff statements
together hold, unpaid-row status, Discounted
status, quotient uniqueness status, whether the
Discounted single iff statement holds, whether
the cheaper single iff statement holds, and
whether an alien witness owner exists.  The six
signatures are distinct and cover every
possibility; the remaining signature combinations
are impossible, grouped as in the previous slice
together with: an alien witness owner with
quotient uniqueness; and no alien witness owner
without quotient uniqueness.  Whether quotient
uniqueness holds, whether an unpaid-row or alien
witness is satisfiable, the necessity projection
over all 71 forms, and the unconditional full
two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienSignatureRecovery
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualQuotientRegime ResidualAlienRegime)
open CGSevenRowSixRegimeSplit
  (ResidualUnpaidQuotientRegime
   ResidualUnpaidAlienRegime)

/-- CollapsedQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
signature. -/
theorem collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧
      RowOwnerPaid c w ∧
      ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
      ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ Discounted c ∧
      QuotientUnique c ∧
      (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      ¬ ((∃ h, AlienWitnessOwner h c w)) := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_signature_iff
        hit).1 h
    have halien :
        ¬ (∃ h, AlienWitnessOwner h c w) := by
      intro hex
      exact
        (CGAlienWitnessUniqueIff.exists_alienWitnessOwner_iff_not_quotientUnique
          hit).1 hex hs.2.2.2.2.2.2.1
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2, halien⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- CollapsedAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
signature. -/
theorem collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧
      RowOwnerPaid c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ¬ (((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      Discounted c ∧
      ¬ QuotientUnique c ∧
      ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      (∃ h, AlienWitnessOwner h c w) := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_signature_iff
        hit).1 h
    have halien :
        ∃ h, AlienWitnessOwner h c w :=
      (CGAlienWitnessUniqueIff.exists_alienWitnessOwner_iff_not_quotientUnique
        hit).2 hs.2.2.2.2.2.2.1
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2, halien⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- ResidualUnpaidQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
signature. -/
theorem residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidQuotientRegime c w ↔
      ResidualRow c w ∧
      ¬ RowOwnerPaid c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      CGWitnessSufficiency.UnpaidRow c w ∧
      Discounted c ∧
      QuotientUnique c ∧
      (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      ¬ ((∃ h, AlienWitnessOwner h c w)) := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_signature_iff
        hit).1 h
    have halien :
        ¬ (∃ h, AlienWitnessOwner h c w) := by
      intro hex
      exact
        (CGAlienWitnessUniqueIff.exists_alienWitnessOwner_iff_not_quotientUnique
          hit).1 hex hs.2.2.2.2.2.2.1
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2, halien⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- ResidualUnpaidAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
signature. -/
theorem residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidAlienRegime c w ↔
      ResidualRow c w ∧
      ¬ RowOwnerPaid c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      CGWitnessSufficiency.UnpaidRow c w ∧
      Discounted c ∧
      ¬ QuotientUnique c ∧
      (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      (∃ h, AlienWitnessOwner h c w) := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_signature_iff
        hit).1 h
    have halien :
        ∃ h, AlienWitnessOwner h c w :=
      (CGAlienWitnessUniqueIff.exists_alienWitnessOwner_iff_not_quotientUnique
        hit).2 hs.2.2.2.2.2.2.1
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2, halien⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- ResidualQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
signature. -/
theorem residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧
      RowOwnerPaid c w ∧
      ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
      ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ Discounted c ∧
      QuotientUnique c ∧
      (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
      ¬ ((∃ h, AlienWitnessOwner h c w)) := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_signature_iff
        hit).1 h
    have halien :
        ¬ (∃ h, AlienWitnessOwner h c w) := by
      intro hex
      exact
        (CGAlienWitnessUniqueIff.exists_alienWitnessOwner_iff_not_quotientUnique
          hit).1 hex hs.2.2.2.2.2.2.1
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2, halien⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- ResidualAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
signature. -/
theorem residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧
      RowOwnerPaid c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ¬ (((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      Discounted c ∧
      ¬ QuotientUnique c ∧
      ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      (∃ h, AlienWitnessOwner h c w) := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_signature_iff
        hit).1 h
    have halien :
        ∃ h, AlienWitnessOwner h c w :=
      (CGAlienWitnessUniqueIff.exists_alienWitnessOwner_iff_not_quotientUnique
        hit).2 hs.2.2.2.2.2.2.1
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2, halien⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Collapsed with failure of row-owner Paid is
impossible. -/
theorem collapsed_not_ownerPaid_alienSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧ ¬ RowOwnerPaid c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.collapsed_not_ownerPaid_cheaperSingleIffSignature_impossible
    hit

/-- Row-owner Paid with an unpaid row is
impossible. -/
theorem ownerPaid_unpaid_alienSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.ownerPaid_unpaid_cheaperSingleIffSignature_impossible
    hit

/-- Failure of row-owner Paid with no unpaid row
is impossible. -/
theorem not_ownerPaid_not_unpaid_alienSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.not_ownerPaid_not_unpaid_cheaperSingleIffSignature_impossible
    hit

/-- Failure of row-owner Paid with no strict price
advantage is impossible. -/
theorem not_ownerPaid_not_cheaper_alienSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.not_ownerPaid_not_cheaper_cheaperSingleIffSignature_impossible
    hit

/-- Failure of row-owner Paid with failure of the
two iff statements together is impossible. -/
theorem not_ownerPaid_not_twoIff_alienSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.not_ownerPaid_not_twoIff_cheaperSingleIffSignature_impossible
    hit

/-- No strict price advantage without quotient
uniqueness is impossible. -/
theorem not_cheaper_not_quotient_alienSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.not_cheaper_not_quotient_cheaperSingleIffSignature_impossible
    hit

/-- Failure of the two iff statements together
with quotient uniqueness is impossible. -/
theorem not_twoIff_quotient_alienSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.not_twoIff_quotient_cheaperSingleIffSignature_impossible
    hit

/-- Row-owner Paid with both a strict price
advantage and the two iff statements together
is impossible. -/
theorem ownerPaid_cheaper_twoIff_alienSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧ weight c < weight (CGRowArithmetic.buyer w) ∧ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.ownerPaid_cheaper_twoIff_cheaperSingleIffSignature_impossible
    hit

/-- Discounted with no strict price advantage is
impossible. -/
theorem discounted_not_cheaper_alienSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (Discounted c ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.discounted_not_cheaper_cheaperSingleIffSignature_impossible
    hit

/-- Failure of Discounted with a strict price
advantage is impossible. -/
theorem not_discounted_cheaper_alienSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ Discounted c ∧ weight c < weight (CGRowArithmetic.buyer w)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.not_discounted_cheaper_cheaperSingleIffSignature_impossible
    hit

/-- The Discounted single iff with neither quotient
uniqueness nor an unpaid row is impossible. -/
theorem singleIff_not_quotient_not_unpaid_alienSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.singleIff_not_quotient_not_unpaid_cheaperSingleIffSignature_impossible
    hit

/-- Failure of the Discounted single iff with
quotient uniqueness is impossible. -/
theorem not_singleIff_quotient_alienSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.not_singleIff_quotient_cheaperSingleIffSignature_impossible
    hit

/-- Failure of the Discounted single iff with an
unpaid row is impossible. -/
theorem not_singleIff_unpaid_alienSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.not_singleIff_unpaid_cheaperSingleIffSignature_impossible
    hit

/-- The cheaper single iff with neither quotient
uniqueness nor an unpaid row is impossible. -/
theorem cheaperSingleIff_not_quotient_not_unpaid_alienSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.cheaperSingleIff_not_quotient_not_unpaid_impossible
    hit

/-- Failure of the cheaper single iff with
quotient uniqueness is impossible. -/
theorem not_cheaperSingleIff_quotient_alienSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.not_cheaperSingleIff_quotient_impossible
    hit

/-- Failure of the cheaper single iff with an
unpaid row is impossible. -/
theorem not_cheaperSingleIff_unpaid_alienSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffSignatureRecovery.not_cheaperSingleIff_unpaid_impossible
    hit

/-- An alien witness owner with quotient
uniqueness is impossible. -/
theorem alien_quotient_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((∃ h, AlienWitnessOwner h c w) ∧ QuotientUnique c) := by
  rintro ⟨hex, hquot⟩
  exact
    (CGAlienWitnessUniqueIff.exists_alienWitnessOwner_iff_not_quotientUnique
      hit).1 hex hquot

/-- No alien witness owner without quotient
uniqueness is impossible. -/
theorem not_alien_not_quotient_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (∃ h, AlienWitnessOwner h c w) ∧ ¬ QuotientUnique c) := by
  rintro ⟨hnothex, hnotquot⟩
  exact hnothex
    ((CGAlienWitnessUniqueIff.exists_alienWitnessOwner_iff_not_quotientUnique
      hit).2 hnotquot)

/-- The six owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
signatures cover every seven-row helper. -/
theorem ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧
        RowOwnerPaid c w ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ Discounted c ∧
        QuotientUnique c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ ((∃ h, AlienWitnessOwner h c w))) ∨
    (CollapsedClass c w ∧
        RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        Discounted c ∧
        ¬ QuotientUnique c ∧
        ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        (∃ h, AlienWitnessOwner h c w)) ∨
    (ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        Discounted c ∧
        QuotientUnique c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ ((∃ h, AlienWitnessOwner h c w))) ∨
    (ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        Discounted c ∧
        ¬ QuotientUnique c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (∃ h, AlienWitnessOwner h c w)) ∨
    (ResidualRow c w ∧
        RowOwnerPaid c w ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ Discounted c ∧
        QuotientUnique c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ ((∃ h, AlienWitnessOwner h c w))) ∨
    (ResidualRow c w ∧
        RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        Discounted c ∧
        ¬ QuotientUnique c ∧
        ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        (∃ h, AlienWitnessOwner h c w)) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
        hit).1 h.1)))))

#print axioms collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
#print axioms collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
#print axioms residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
#print axioms residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
#print axioms residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
#print axioms residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_iff
#print axioms collapsed_not_ownerPaid_alienSignature_impossible
#print axioms ownerPaid_unpaid_alienSignature_impossible
#print axioms not_ownerPaid_not_unpaid_alienSignature_impossible
#print axioms not_ownerPaid_not_cheaper_alienSignature_impossible
#print axioms not_ownerPaid_not_twoIff_alienSignature_impossible
#print axioms not_cheaper_not_quotient_alienSignature_impossible
#print axioms not_twoIff_quotient_alienSignature_impossible
#print axioms ownerPaid_cheaper_twoIff_alienSignature_impossible
#print axioms discounted_not_cheaper_alienSignature_impossible
#print axioms not_discounted_cheaper_alienSignature_impossible
#print axioms singleIff_not_quotient_not_unpaid_alienSignature_impossible
#print axioms not_singleIff_quotient_alienSignature_impossible
#print axioms not_singleIff_unpaid_alienSignature_impossible
#print axioms cheaperSingleIff_not_quotient_not_unpaid_alienSignature_impossible
#print axioms not_cheaperSingleIff_quotient_alienSignature_impossible
#print axioms not_cheaperSingleIff_unpaid_alienSignature_impossible
#print axioms alien_quotient_impossible
#print axioms not_alien_not_quotient_impossible
#print axioms ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienSignatureRecovery
