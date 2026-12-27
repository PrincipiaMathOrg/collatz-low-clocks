import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery
import Collatz.Community.Ledger.CGSevenRowSixRegimeSplit
import Collatz.Community.Ledger.CGSevenRowRegimeTruthTable

/-! Owner-Paid, cheaper, two-iff, unpaid-row and
Discounted signature recovery for the six regimes of the
conditional discount test (notes n-2d3dd0019b,
n-43c0fecfba), continuing
`CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery`
and `CGSevenRowSixRegimeSplit`.  On a seven-row
helper each of the six regimes is recovered from
its signature: location (collapsed or residual),
row-owner Paid status, strict price advantage
status, whether both single iff statements
together hold, unpaid-row status, Discounted
status, and quotient uniqueness status.  The six signatures are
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
namespace CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery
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
Discounted signature. -/
theorem collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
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
      QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).1 h
    have hdisc : ¬ Discounted c :=
      fun hd => hs.2.2.1
        ((CGSevenRowRegimeTruthTable.discounted_iff_cheaper
          hit).1 hd)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hdisc, hs.2.2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, -, h7⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h7⟩

/-- CollapsedAlienRegime owner-Paid cheaper two-iff unpaid
Discounted signature. -/
theorem collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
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
      ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).1 h
    have hdisc : Discounted c :=
      (CGSevenRowRegimeTruthTable.discounted_iff_cheaper
        hit).2 hs.2.2.1
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hdisc, hs.2.2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, -, h7⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h7⟩

/-- ResidualUnpaidQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted signature. -/
theorem residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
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
      QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).1 h
    have hdisc : Discounted c :=
      (CGSevenRowRegimeTruthTable.discounted_iff_cheaper
        hit).2 hs.2.2.1
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hdisc, hs.2.2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, -, h7⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h7⟩

/-- ResidualUnpaidAlienRegime owner-Paid cheaper two-iff unpaid
Discounted signature. -/
theorem residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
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
      ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).1 h
    have hdisc : Discounted c :=
      (CGSevenRowRegimeTruthTable.discounted_iff_cheaper
        hit).2 hs.2.2.1
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hdisc, hs.2.2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, -, h7⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h7⟩

/-- ResidualQuotientRegime owner-Paid cheaper two-iff unpaid
Discounted signature. -/
theorem residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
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
      QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).1 h
    have hdisc : ¬ Discounted c :=
      fun hd => hs.2.2.1
        ((CGSevenRowRegimeTruthTable.discounted_iff_cheaper
          hit).1 hd)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hdisc, hs.2.2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, -, h7⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h7⟩

/-- ResidualAlienRegime owner-Paid cheaper two-iff unpaid
Discounted signature. -/
theorem residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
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
      ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).1 h
    have hdisc : Discounted c :=
      (CGSevenRowRegimeTruthTable.discounted_iff_cheaper
        hit).2 hs.2.2.1
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.1, hdisc, hs.2.2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, -, h7⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_signature_iff
        hit).2 ⟨h1, h2, h3, h4, h5, h7⟩

/-- Collapsed with failure of row-owner Paid is
impossible. -/
theorem collapsed_not_ownerPaid_discountedSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧ ¬ RowOwnerPaid c w) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.collapsed_not_ownerPaid_unpaidSignature_impossible
    hit

/-- Row-owner Paid with an unpaid row is
impossible. -/
theorem ownerPaid_unpaid_discountedSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  rintro ⟨hpaid, hunpaid⟩
  exact
    (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
      hpaid) hunpaid

/-- Failure of row-owner Paid with no unpaid row
is impossible. -/
theorem not_ownerPaid_not_unpaid_discountedSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  rintro ⟨hnotpaid, hnotunpaid⟩
  exact hnotpaid
    (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.2
      hnotunpaid)

/-- Failure of row-owner Paid with no strict price
advantage is impossible. -/
theorem not_ownerPaid_not_cheaper_discountedSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.not_ownerPaid_not_cheaper_unpaidSignature_impossible
    hit

/-- Failure of row-owner Paid with failure of the
two iff statements together is impossible. -/
theorem not_ownerPaid_not_twoIff_discountedSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧ ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.not_ownerPaid_not_twoIff_unpaidSignature_impossible
    hit

/-- No strict price advantage without quotient
uniqueness is impossible. -/
theorem not_cheaper_not_quotient_discountedSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧ ¬ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.not_cheaper_not_quotient_unpaidSignature_impossible
    hit

/-- Failure of the two iff statements together
with quotient uniqueness is impossible. -/
theorem not_twoIff_quotient_discountedSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧ QuotientUnique c) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.not_twoIff_quotient_unpaidSignature_impossible
    hit

/-- Row-owner Paid with both a strict price
advantage and the two iff statements together
is impossible. -/
theorem ownerPaid_cheaper_twoIff_discountedSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧ weight c < weight (CGRowArithmetic.buyer w) ∧ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  exact CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidSignatureRecovery.ownerPaid_cheaper_twoIff_unpaidSignature_impossible
    hit

/-- Discounted with no strict price advantage is
impossible. -/
theorem discounted_not_cheaper_discountedSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (Discounted c ∧ ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  rintro ⟨hdisc, hnotcheap⟩
  exact hnotcheap
    ((CGSevenRowRegimeTruthTable.discounted_iff_cheaper
      hit).1 hdisc)

/-- Failure of Discounted with a strict price
advantage is impossible. -/
theorem not_discounted_cheaper_discountedSignature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ Discounted c ∧ weight c < weight (CGRowArithmetic.buyer w)) := by
  rintro ⟨hnotdisc, hcheap⟩
  exact hnotdisc
    ((CGSevenRowRegimeTruthTable.discounted_iff_cheaper
      hit).2 hcheap)

/-- The six owner-Paid cheaper two-iff unpaid
Discounted signatures cover every seven-row helper. -/
theorem ownerPaid_cheaper_twoIff_unpaid_discounted_signature_cover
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
        QuotientUnique c) ∨
    (CollapsedClass c w ∧
        RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        Discounted c ∧
        ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        Discounted c ∧
        QuotientUnique c) ∨
    (ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        Discounted c ∧
        ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧
        RowOwnerPaid c w ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ Discounted c ∧
        QuotientUnique c) ∨
    (ResidualRow c w ∧
        RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        Discounted c ∧
        ¬ QuotientUnique c) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
        hit).1 h.1)))))

#print axioms collapsedQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
#print axioms collapsedAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
#print axioms residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
#print axioms residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
#print axioms residualQuotientRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
#print axioms residualAlienRegime_ownerPaid_cheaper_twoIff_unpaid_discounted_signature_iff
#print axioms collapsed_not_ownerPaid_discountedSignature_impossible
#print axioms ownerPaid_unpaid_discountedSignature_impossible
#print axioms not_ownerPaid_not_unpaid_discountedSignature_impossible
#print axioms not_ownerPaid_not_cheaper_discountedSignature_impossible
#print axioms not_ownerPaid_not_twoIff_discountedSignature_impossible
#print axioms not_cheaper_not_quotient_discountedSignature_impossible
#print axioms not_twoIff_quotient_discountedSignature_impossible
#print axioms ownerPaid_cheaper_twoIff_discountedSignature_impossible
#print axioms discounted_not_cheaper_discountedSignature_impossible
#print axioms not_discounted_cheaper_discountedSignature_impossible
#print axioms ownerPaid_cheaper_twoIff_unpaid_discounted_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffUnpaidDiscountedSignatureRecovery
