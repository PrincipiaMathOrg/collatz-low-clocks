import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery
import Collatz.Community.Ledger.CGWitnessQuotientUnique
import Collatz.Community.Ledger.CGWitnessPickUnique
import Collatz.Community.Ledger.CGSevenRowSixRegimeSplit

/-! Owner-Paid, cheaper, two-iff, unpaid-row,
Discounted, discounted single-iff, cheaper
single-iff, alien-witness-owner and
witness-owner-uniqueness and
pick-uniqueness signature recovery for the six regimes of the conditional
discount test (notes n-2d3dd0019b,
n-43c0fecfba), continuing
`CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery`,
`CGWitnessQuotientUnique` and
`CGSevenRowSixRegimeSplit`.  On a seven-row
helper each of the six regimes is recovered from
its signature: location (collapsed or residual),
row-owner Paid status, strict price advantage
status, whether both single iff statements
together hold, unpaid-row status, Discounted
status, quotient uniqueness status, whether the
Discounted single iff statement holds, whether
the cheaper single iff statement holds, and
whether an alien witness owner exists, and
whether witness-owner uniqueness holds, and
whether pick uniqueness holds.  The six
signatures are distinct and cover every
possibility; the remaining signature combinations
are impossible, grouped as in the previous slice
together with: pick uniqueness
without witness-owner uniqueness; and failure of
pick uniqueness with witness-owner uniqueness.  Whether quotient/witness-owner/pick
uniqueness holds, whether an unpaid-row or alien
witness is satisfiable, the necessity projection
over all 71 forms, and the unconditional full
two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueSignatureRecovery
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)
open CGTerminalWitnessUnique (WitnessOwnerUnique)
open CGWitnessPickUnique (PickUnique)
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
witness-uniqueness pick-uniqueness signature. -/
theorem collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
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
      ¬ ((∃ h, AlienWitnessOwner h c w)) ∧
      WitnessOwnerUnique c ∧
      PickUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_signature_iff
        hit).1 h
    have hpick : PickUnique c :=
      (CGWitnessPickUnique.witnessOwnerUnique_iff_pickUnique).1
        hs.2.2.2.2.2.2.2.2.2.2
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2,
      hpick⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- CollapsedAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness signature. -/
theorem collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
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
      (∃ h, AlienWitnessOwner h c w) ∧
      ¬ WitnessOwnerUnique c ∧
      ¬ PickUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_signature_iff
        hit).1 h
    have hpick : ¬ PickUnique c := by
      intro hp
      exact hs.2.2.2.2.2.2.2.2.2.2
        ((CGWitnessPickUnique.witnessOwnerUnique_iff_pickUnique).2
          hp)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2,
      hpick⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- ResidualUnpaidQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness signature. -/
theorem residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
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
      ¬ ((∃ h, AlienWitnessOwner h c w)) ∧
      WitnessOwnerUnique c ∧
      PickUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_signature_iff
        hit).1 h
    have hpick : PickUnique c :=
      (CGWitnessPickUnique.witnessOwnerUnique_iff_pickUnique).1
        hs.2.2.2.2.2.2.2.2.2.2
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2,
      hpick⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- ResidualUnpaidAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness signature. -/
theorem residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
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
      (∃ h, AlienWitnessOwner h c w) ∧
      ¬ WitnessOwnerUnique c ∧
      ¬ PickUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_signature_iff
        hit).1 h
    have hpick : ¬ PickUnique c := by
      intro hp
      exact hs.2.2.2.2.2.2.2.2.2.2
        ((CGWitnessPickUnique.witnessOwnerUnique_iff_pickUnique).2
          hp)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2,
      hpick⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- ResidualQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness signature. -/
theorem residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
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
      ¬ ((∃ h, AlienWitnessOwner h c w)) ∧
      WitnessOwnerUnique c ∧
      PickUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_signature_iff
        hit).1 h
    have hpick : PickUnique c :=
      (CGWitnessPickUnique.witnessOwnerUnique_iff_pickUnique).1
        hs.2.2.2.2.2.2.2.2.2.2
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2,
      hpick⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- ResidualAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien
witness-uniqueness pick-uniqueness signature. -/
theorem residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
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
      (∃ h, AlienWitnessOwner h c w) ∧
      ¬ WitnessOwnerUnique c ∧
      ¬ PickUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_signature_iff
        hit).1 h
    have hpick : ¬ PickUnique c := by
      intro hp
      exact hs.2.2.2.2.2.2.2.2.2.2
        ((CGWitnessPickUnique.witnessOwnerUnique_iff_pickUnique).2
          hp)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2,
      hpick⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Collapsed with failure of row-owner Paid is
impossible. -/
theorem collapsed_not_ownerPaid_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧ ¬ RowOwnerPaid c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.collapsed_not_ownerPaid_witnessUniqueSignature_impossible
    hit

/-- Row-owner Paid with an unpaid row is
impossible. -/
theorem ownerPaid_unpaid_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.ownerPaid_unpaid_witnessUniqueSignature_impossible
    hit

/-- Failure of row-owner Paid with no unpaid row
is impossible. -/
theorem not_ownerPaid_not_unpaid_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.not_ownerPaid_not_unpaid_witnessUniqueSignature_impossible
    hit

/-- Failure of row-owner Paid with no strict price
advantage is impossible. -/
theorem not_ownerPaid_not_cheaper_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.not_ownerPaid_not_cheaper_witnessUniqueSignature_impossible
    hit

/-- Failure of row-owner Paid with failure of the
two iff statements together is impossible. -/
theorem not_ownerPaid_not_twoIff_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.not_ownerPaid_not_twoIff_witnessUniqueSignature_impossible
    hit

/-- No strict price advantage without quotient
uniqueness is impossible. -/
theorem not_cheaper_not_quotient_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.not_cheaper_not_quotient_witnessUniqueSignature_impossible
    hit

/-- Failure of the two iff statements together
with quotient uniqueness is impossible. -/
theorem not_twoIff_quotient_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.not_twoIff_quotient_witnessUniqueSignature_impossible
    hit

/-- Row-owner Paid with both a strict price
advantage and the two iff statements together
is impossible. -/
theorem ownerPaid_cheaper_twoIff_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧ weight c < weight (CGRowArithmetic.buyer w) ∧ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.ownerPaid_cheaper_twoIff_witnessUniqueSignature_impossible
    hit

/-- Discounted with no strict price advantage is
impossible. -/
theorem discounted_not_cheaper_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (Discounted c ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.discounted_not_cheaper_witnessUniqueSignature_impossible
    hit

/-- Failure of Discounted with a strict price
advantage is impossible. -/
theorem not_discounted_cheaper_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ Discounted c ∧ weight c < weight (CGRowArithmetic.buyer w)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.not_discounted_cheaper_witnessUniqueSignature_impossible
    hit

/-- The Discounted single iff with neither quotient
uniqueness nor an unpaid row is impossible. -/
theorem singleIff_not_quotient_not_unpaid_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.singleIff_not_quotient_not_unpaid_witnessUniqueSignature_impossible
    hit

/-- Failure of the Discounted single iff with
quotient uniqueness is impossible. -/
theorem not_singleIff_quotient_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.not_singleIff_quotient_witnessUniqueSignature_impossible
    hit

/-- Failure of the Discounted single iff with an
unpaid row is impossible. -/
theorem not_singleIff_unpaid_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.not_singleIff_unpaid_witnessUniqueSignature_impossible
    hit

/-- The cheaper single iff with neither quotient
uniqueness nor an unpaid row is impossible. -/
theorem cheaperSingleIff_not_quotient_not_unpaid_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.cheaperSingleIff_not_quotient_not_unpaid_witnessUniqueSignature_impossible
    hit

/-- Failure of the cheaper single iff with
quotient uniqueness is impossible. -/
theorem not_cheaperSingleIff_quotient_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.not_cheaperSingleIff_quotient_witnessUniqueSignature_impossible
    hit

/-- Failure of the cheaper single iff with an
unpaid row is impossible. -/
theorem not_cheaperSingleIff_unpaid_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.not_cheaperSingleIff_unpaid_witnessUniqueSignature_impossible
    hit

/-- An alien witness owner with quotient
uniqueness is impossible. -/
theorem alien_quotient_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((∃ h, AlienWitnessOwner h c w) ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.alien_quotient_witnessUniqueSignature_impossible
    hit

/-- No alien witness owner without quotient
uniqueness is impossible. -/
theorem not_alien_not_quotient_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (∃ h, AlienWitnessOwner h c w) ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.not_alien_not_quotient_witnessUniqueSignature_impossible
    hit

/-- Witness-owner uniqueness without quotient
uniqueness is impossible. -/
theorem witnessUnique_not_quotient_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (WitnessOwnerUnique c ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.witnessUnique_not_quotient_impossible
    hit

/-- Failure of witness-owner uniqueness with
quotient uniqueness is impossible. -/
theorem not_witnessUnique_quotient_pickUniqueSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ WitnessOwnerUnique c ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniqueSignatureRecovery.not_witnessUnique_quotient_impossible
    hit

/-- Pick uniqueness without witness-owner
uniqueness is impossible. -/
theorem pickUnique_not_witnessUnique_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (PickUnique c ∧ ¬ WitnessOwnerUnique c) := by
  rintro ⟨hp, hnotwit⟩
  exact hnotwit
    ((CGWitnessPickUnique.witnessOwnerUnique_iff_pickUnique).2
      hp)

/-- Failure of pick uniqueness with witness-owner
uniqueness is impossible. -/
theorem not_pickUnique_witnessUnique_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ PickUnique c ∧ WitnessOwnerUnique c) := by
  rintro ⟨hnothp, hwit⟩
  exact hnothp
    ((CGWitnessPickUnique.witnessOwnerUnique_iff_pickUnique).1
      hwit)

/-- The six owner-Paid cheaper two-iff unpaid
Discounted single-iff cheaper-single-iff alien witness-uniqueness pick-uniqueness
signatures cover every seven-row helper. -/
theorem ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_cover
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
        ¬ ((∃ h, AlienWitnessOwner h c w)) ∧
        WitnessOwnerUnique c ∧
        PickUnique c) ∨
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
        (∃ h, AlienWitnessOwner h c w) ∧
        ¬ WitnessOwnerUnique c ∧
        ¬ PickUnique c) ∨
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
        ¬ ((∃ h, AlienWitnessOwner h c w)) ∧
        WitnessOwnerUnique c ∧
        PickUnique c) ∨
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
        (∃ h, AlienWitnessOwner h c w) ∧
        ¬ WitnessOwnerUnique c ∧
        ¬ PickUnique c) ∨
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
        ¬ ((∃ h, AlienWitnessOwner h c w)) ∧
        WitnessOwnerUnique c ∧
        PickUnique c) ∨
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
        (∃ h, AlienWitnessOwner h c w) ∧
        ¬ WitnessOwnerUnique c ∧
        ¬ PickUnique c) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
        hit).1 h.1)))))

#print axioms collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
#print axioms collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
#print axioms residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
#print axioms residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
#print axioms residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
#print axioms residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_iff
#print axioms collapsed_not_ownerPaid_pickUniqueSignature_impossible
#print axioms ownerPaid_unpaid_pickUniqueSignature_impossible
#print axioms not_ownerPaid_not_unpaid_pickUniqueSignature_impossible
#print axioms not_ownerPaid_not_cheaper_pickUniqueSignature_impossible
#print axioms not_ownerPaid_not_twoIff_pickUniqueSignature_impossible
#print axioms not_cheaper_not_quotient_pickUniqueSignature_impossible
#print axioms not_twoIff_quotient_pickUniqueSignature_impossible
#print axioms ownerPaid_cheaper_twoIff_pickUniqueSignature_impossible
#print axioms discounted_not_cheaper_pickUniqueSignature_impossible
#print axioms not_discounted_cheaper_pickUniqueSignature_impossible
#print axioms singleIff_not_quotient_not_unpaid_pickUniqueSignature_impossible
#print axioms not_singleIff_quotient_pickUniqueSignature_impossible
#print axioms not_singleIff_unpaid_pickUniqueSignature_impossible
#print axioms cheaperSingleIff_not_quotient_not_unpaid_pickUniqueSignature_impossible
#print axioms not_cheaperSingleIff_quotient_pickUniqueSignature_impossible
#print axioms not_cheaperSingleIff_unpaid_pickUniqueSignature_impossible
#print axioms alien_quotient_pickUniqueSignature_impossible
#print axioms not_alien_not_quotient_pickUniqueSignature_impossible
#print axioms witnessUnique_not_quotient_pickUniqueSignature_impossible
#print axioms not_witnessUnique_quotient_pickUniqueSignature_impossible
#print axioms pickUnique_not_witnessUnique_impossible
#print axioms not_pickUnique_witnessUnique_impossible
#print axioms ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_cheaperSingleIff_alien_witnessUnique_pickUnique_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffCheaperSingleIffAlienWitnessUniquePickUniqueSignatureRecovery
