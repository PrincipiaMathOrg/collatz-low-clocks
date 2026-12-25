import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery
import Collatz.Community.Ledger.CGSevenRowSingleIffAlien
import Collatz.Community.Ledger.CGSevenRowSixRegimeSplit

/-! Owner-Paid, cheaper, two-iff, unpaid-row,
Discounted and discounted single-iff signature
recovery for the six regimes of the conditional
discount test (notes n-2d3dd0019b, n-43c0fecfba),
continuing
`CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery`,
`CGSevenRowSingleIffAlien` and
`CGSevenRowSixRegimeSplit`.  On a seven-row
helper each of the six regimes is recovered from
its signature: location (collapsed or residual),
row-owner Paid status, strict price advantage
status, whether both single iff statements
together hold, unpaid-row status, Discounted
status, quotient uniqueness status, and whether
the Discounted single iff statement holds.  The
six signatures are distinct and cover every
possibility; the remaining signature combinations
are impossible, grouped as in the previous slice
together with: the Discounted single iff with
neither quotient uniqueness nor an unpaid row;
and failure of the Discounted single iff with
quotient uniqueness, or with an unpaid row.
Whether quotient uniqueness holds, whether an
unpaid-row or alien witness is satisfiable, the
necessity projection over all 71 forms, and the
unconditional full two iff statements remain
open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffSignatureRecovery
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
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
Discounted single-iff signature. -/
theorem collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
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
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).1 h
    have hsingle :
        Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w :=
      (CGSevenRowSingleIffAlien.discounted_single_iff_iff_quotientUnique_or_unpaidRow
        hit).2 (Or.inl hs.2.2.2.2.2.2)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2,
      hsingle⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- CollapsedAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff signature. -/
theorem collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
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
          CGWitnessSufficiency.UnpaidRow c w)) := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).1 h
    have hsingle :
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
      intro hiff
      exact hs.2.2.2.2.1 (hiff.1 hs.2.2.2.2.2.1)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2,
      hsingle⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- ResidualUnpaidQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff signature. -/
theorem residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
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
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).1 h
    have hsingle :
        Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w :=
      (CGSevenRowSingleIffAlien.discounted_single_iff_iff_quotientUnique_or_unpaidRow
        hit).2 (Or.inl hs.2.2.2.2.2.2)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2,
      hsingle⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- ResidualUnpaidAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff signature. -/
theorem residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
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
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).1 h
    have hsingle :
        Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w :=
      (CGSevenRowSingleIffAlien.discounted_single_iff_iff_quotientUnique_or_unpaidRow
        hit).2 (Or.inr hs.2.2.2.2.1)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2,
      hsingle⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- ResidualQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff signature. -/
theorem residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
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
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).1 h
    have hsingle :
        Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w :=
      (CGSevenRowSingleIffAlien.discounted_single_iff_iff_quotientUnique_or_unpaidRow
        hit).2 (Or.inl hs.2.2.2.2.2.2)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2,
      hsingle⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- ResidualAlienRegime owner-Paid cheaper two-iff unpaid
Discounted single-iff signature. -/
theorem residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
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
          CGWitnessSufficiency.UnpaidRow c w)) := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).1 h
    have hsingle :
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
      intro hiff
      exact hs.2.2.2.2.1 (hiff.1 hs.2.2.2.2.2.1)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2,
      hsingle⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, -⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Collapsed with failure of row-owner Paid is
impossible. -/
theorem collapsed_not_ownerPaid_singleIffSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧ ¬ RowOwnerPaid c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.collapsed_not_ownerPaid_discountedSignature_impossible
    hit

/-- Row-owner Paid with an unpaid row is
impossible. -/
theorem ownerPaid_unpaid_singleIffSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.ownerPaid_unpaid_discountedSignature_impossible
    hit

/-- Failure of row-owner Paid with no unpaid row
is impossible. -/
theorem not_ownerPaid_not_unpaid_singleIffSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.not_ownerPaid_not_unpaid_discountedSignature_impossible
    hit

/-- Failure of row-owner Paid with no strict price
advantage is impossible. -/
theorem not_ownerPaid_not_cheaper_singleIffSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.not_ownerPaid_not_cheaper_discountedSignature_impossible
    hit

/-- Failure of row-owner Paid with failure of the
two iff statements together is impossible. -/
theorem not_ownerPaid_not_twoIff_singleIffSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.not_ownerPaid_not_twoIff_discountedSignature_impossible
    hit

/-- No strict price advantage without quotient
uniqueness is impossible. -/
theorem not_cheaper_not_quotient_singleIffSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.not_cheaper_not_quotient_discountedSignature_impossible
    hit

/-- Failure of the two iff statements together
with quotient uniqueness is impossible. -/
theorem not_twoIff_quotient_singleIffSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.not_twoIff_quotient_discountedSignature_impossible
    hit

/-- Row-owner Paid with both a strict price
advantage and the two iff statements together
is impossible. -/
theorem ownerPaid_cheaper_twoIff_singleIffSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧ weight c < weight (CGRowArithmetic.buyer w) ∧ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.ownerPaid_cheaper_twoIff_discountedSignature_impossible
    hit

/-- Discounted with no strict price advantage is
impossible. -/
theorem discounted_not_cheaper_singleIffSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (Discounted c ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.discounted_not_cheaper_discountedSignature_impossible
    hit

/-- Failure of Discounted with a strict price
advantage is impossible. -/
theorem not_discounted_cheaper_singleIffSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ Discounted c ∧ weight c < weight (CGRowArithmetic.buyer w)) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery.not_discounted_cheaper_discountedSignature_impossible
    hit

/-- The Discounted single iff with neither quotient
uniqueness nor an unpaid row is impossible. -/
theorem singleIff_not_quotient_not_unpaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  rintro ⟨hsingle, hnotquot, hnotunpaid⟩
  rcases
      (CGSevenRowSingleIffAlien.discounted_single_iff_iff_quotientUnique_or_unpaidRow
        hit).1 hsingle with hquot | hunpaid
  · exact hnotquot hquot
  · exact hnotunpaid hunpaid

/-- Failure of the Discounted single iff with
quotient uniqueness is impossible. -/
theorem not_singleIff_quotient_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) := by
  rintro ⟨hnotsingle, hquot⟩
  exact hnotsingle
    ((CGSevenRowSingleIffAlien.discounted_single_iff_iff_quotientUnique_or_unpaidRow
      hit).2 (Or.inl hquot))

/-- Failure of the Discounted single iff with an
unpaid row is impossible. -/
theorem not_singleIff_unpaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  rintro ⟨hnotsingle, hunpaid⟩
  exact hnotsingle
    ((CGSevenRowSingleIffAlien.discounted_single_iff_iff_quotientUnique_or_unpaidRow
      hit).2 (Or.inr hunpaid))

/-- The six owner-Paid cheaper two-iff unpaid
Discounted single-iff signatures cover every
seven-row helper. -/
theorem ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_cover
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
          CGWitnessSufficiency.UnpaidRow c w)) ∨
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
          CGWitnessSufficiency.UnpaidRow c w))) ∨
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
          CGWitnessSufficiency.UnpaidRow c w)) ∨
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
          CGWitnessSufficiency.UnpaidRow c w)) ∨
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
          CGWitnessSufficiency.UnpaidRow c w)) ∨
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
          CGWitnessSufficiency.UnpaidRow c w))) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
        hit).1 h.1)))))

#print axioms collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
#print axioms collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
#print axioms residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
#print axioms residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
#print axioms residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
#print axioms residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_iff
#print axioms collapsed_not_ownerPaid_singleIffSignature_impossible
#print axioms ownerPaid_unpaid_singleIffSignature_impossible
#print axioms not_ownerPaid_not_unpaid_singleIffSignature_impossible
#print axioms not_ownerPaid_not_cheaper_singleIffSignature_impossible
#print axioms not_ownerPaid_not_twoIff_singleIffSignature_impossible
#print axioms not_cheaper_not_quotient_singleIffSignature_impossible
#print axioms not_twoIff_quotient_singleIffSignature_impossible
#print axioms ownerPaid_cheaper_twoIff_singleIffSignature_impossible
#print axioms discounted_not_cheaper_singleIffSignature_impossible
#print axioms not_discounted_cheaper_singleIffSignature_impossible
#print axioms singleIff_not_quotient_not_unpaid_impossible
#print axioms not_singleIff_quotient_impossible
#print axioms not_singleIff_unpaid_impossible
#print axioms ownerPaid_cheaper_twoIff_unpaid_discounted_singleIff_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSingleIffSignatureRecovery
