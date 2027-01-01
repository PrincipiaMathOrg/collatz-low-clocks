import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery
import Collatz.Community.Ledger.CGSevenRowSixRegimeSplit

/-! Owner-Paid, cheaper, two-iff and unpaid-row
signature recovery for the six regimes of the
conditional discount test (notes n-2d3dd0019b,
n-43c0fecfba), continuing
`CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery`
and `CGSevenRowSixRegimeSplit`.  On a seven-row
helper each of the six regimes is recovered from
its signature: location (collapsed or residual),
row-owner Paid status, strict price advantage
status, whether both single iff statements
together hold, unpaid-row status, and quotient
uniqueness status.  The six signatures are
distinct and cover every possibility; the
remaining signature combinations are impossible,
grouped as: collapsed with failure of row-owner
Paid; row-owner Paid with an unpaid row, or
failure of both; failure of row-owner Paid with
no strict price advantage, or with failure of
the two iff statements together; no strict price
advantage without quotient uniqueness; failure
of the two iff statements together with quotient
uniqueness; and row-owner Paid with both a strict
price advantage and the two iff statements
together.  Whether quotient uniqueness holds,
whether an unpaid-row or alien witness is
satisfiable, the necessity projection over all
71 forms, and the unconditional full two iff
statements remain open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery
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
signature. -/
theorem collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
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
      QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).1 h
    have hunpaid :
        ¬ CGWitnessSufficiency.UnpaidRow c w :=
      CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        hs.2.1
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hunpaid, hs.2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, -, h6⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h6⟩

/-- CollapsedAlienRegime owner-Paid cheaper two-iff unpaid
signature. -/
theorem collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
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
      ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).1 h
    have hunpaid :
        ¬ CGWitnessSufficiency.UnpaidRow c w :=
      CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        hs.2.1
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hunpaid, hs.2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, -, h6⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h6⟩

/-- ResidualUnpaidQuotientRegime owner-Paid cheaper two-iff unpaid
signature. -/
theorem residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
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
      QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).1 h
    have hunpaid :
        CGWitnessSufficiency.UnpaidRow c w :=
      (CGSevenRowSixRegimeSplit.unpaidRow_iff_six_regimes
        hit).2 (Or.inl h)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hunpaid, hs.2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, -, h6⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h6⟩

/-- ResidualUnpaidAlienRegime owner-Paid cheaper two-iff unpaid
signature. -/
theorem residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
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
      ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).1 h
    have hunpaid :
        CGWitnessSufficiency.UnpaidRow c w :=
      (CGSevenRowSixRegimeSplit.unpaidRow_iff_six_regimes
        hit).2 (Or.inr h)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hunpaid, hs.2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, -, h6⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h6⟩

/-- ResidualQuotientRegime owner-Paid cheaper two-iff unpaid
signature. -/
theorem residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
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
      QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).1 h
    have hunpaid :
        ¬ CGWitnessSufficiency.UnpaidRow c w :=
      CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        hs.2.1
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hunpaid, hs.2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, -, h6⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h6⟩

/-- ResidualAlienRegime owner-Paid cheaper two-iff unpaid
signature. -/
theorem residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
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
      ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).1 h
    have hunpaid :
        ¬ CGWitnessSufficiency.UnpaidRow c w :=
      CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        hs.2.1
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hunpaid, hs.2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, -, h6⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h6⟩

/-- Collapsed with failure of row-owner Paid is
impossible. -/
theorem collapsed_not_ownerPaid_unpaidSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧ ¬ RowOwnerPaid c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.collapsed_not_ownerPaid_ownerPaidCheaperTwoIff_impossible
    hit

/-- Row-owner Paid with an unpaid row is
impossible. -/
theorem ownerPaid_unpaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  rintro ⟨hpaid, hunpaid⟩
  exact
    (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
      hpaid) hunpaid

/-- Failure of row-owner Paid with no unpaid row
is impossible. -/
theorem not_ownerPaid_not_unpaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  rintro ⟨hnotpaid, hnotunpaid⟩
  exact hnotpaid
    (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.2
      hnotunpaid)

/-- Failure of row-owner Paid with no strict price
advantage is impossible. -/
theorem not_ownerPaid_not_cheaper_unpaidSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.not_ownerPaid_not_cheaper_impossible
    hit

/-- Failure of row-owner Paid with failure of the
two iff statements together is impossible. -/
theorem not_ownerPaid_not_twoIff_unpaidSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.not_ownerPaid_not_twoIff_impossible
    hit

/-- No strict price advantage without quotient
uniqueness is impossible. -/
theorem not_cheaper_not_quotient_unpaidSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.not_cheaper_not_quotient_impossible
    hit

/-- Failure of the two iff statements together
with quotient uniqueness is impossible. -/
theorem not_twoIff_quotient_unpaidSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.not_twoIff_quotient_impossible
    hit

/-- Row-owner Paid with both a strict price
advantage and the two iff statements together
is impossible. -/
theorem ownerPaid_cheaper_twoIff_unpaidSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧ weight c < weight (CGRowArithmetic.buyer w) ∧ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery.ownerPaid_cheaper_twoIff_impossible
    hit

/-- The six owner-Paid cheaper two-iff unpaid
signatures cover every seven-row helper. -/
theorem ownerPaid_cheaper_twoIff_unpaid_signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧
        RowOwnerPaid c w ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c) ∨
    (CollapsedClass c w ∧
        RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c) ∨
    (ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧
        RowOwnerPaid c w ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c) ∨
    (ResidualRow c w ∧
        RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).1 h.1)))))

#print axioms collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
#print axioms collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
#print axioms residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
#print axioms residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
#print axioms residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
#print axioms residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
#print axioms collapsed_not_ownerPaid_unpaidSignature_impossible
#print axioms ownerPaid_unpaid_impossible
#print axioms not_ownerPaid_not_unpaid_impossible
#print axioms not_ownerPaid_not_cheaper_unpaidSignature_impossible
#print axioms not_ownerPaid_not_twoIff_unpaidSignature_impossible
#print axioms not_cheaper_not_quotient_unpaidSignature_impossible
#print axioms not_twoIff_quotient_unpaidSignature_impossible
#print axioms ownerPaid_cheaper_twoIff_unpaidSignature_impossible
#print axioms ownerPaid_cheaper_twoIff_unpaid_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery
