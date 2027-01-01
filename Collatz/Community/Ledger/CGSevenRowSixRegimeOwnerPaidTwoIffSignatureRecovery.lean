import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidSignatureRecovery
import Collatz.Community.Ledger.CGSevenRowSixRegimeObservableRecovery

/-! Owner-Paid and two-iff signature recovery
for the six regimes of the conditional discount
test (notes n-2d3dd0019b, n-43c0fecfba),
continuing
`CGSevenRowSixRegimeOwnerPaidSignatureRecovery`
and `CGSevenRowSixRegimeObservableRecovery`.  On
a seven-row helper each of the six regimes is
recovered from its signature: location (collapsed
or residual), row-owner Paid status, whether both
single iff statements together hold, and quotient
uniqueness status.  The six signatures
are distinct and cover every possibility; the
remaining signature combinations are impossible,
grouped as: collapsed with failure of row-owner
Paid; failure of both row-owner Paid and
the two iff statements together; row-owner Paid and the
two iff statements together without quotient uniqueness;
and row-owner Paid and quotient uniqueness
without the two iff statements together.
Whether quotient uniqueness holds, whether an
unpaid-row or alien witness is satisfiable, the
necessity projection over all 71 forms, and the
unconditional full two iff statements remain
open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery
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

/-- CollapsedQuotientRegime owner-Paid two-iff signature. -/
theorem collapsedQuotientRegime_ownerPaid_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧
        RowOwnerPaid c w ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        QuotientUnique c := by
  constructor
  · intro h
    have hs := (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.collapsedQuotientRegime_ownerPaid_signature_iff
      hit).1 h
    have hsingle : (Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w) :=
      (CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).2 (Or.inl h)
    exact ⟨hs.1, hs.2.1, hsingle, hs.2.2⟩
  · rintro ⟨h1, h2, -, h4⟩
    exact (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.collapsedQuotientRegime_ownerPaid_signature_iff
      hit).2 ⟨h1, h2, h4⟩

/-- CollapsedAlienRegime owner-Paid two-iff signature. -/
theorem collapsedAlienRegime_ownerPaid_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧
        RowOwnerPaid c w ∧
        ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs := (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.collapsedAlienRegime_ownerPaid_signature_iff
      hit).1 h
    have hsingle : ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) :=
      (CGSevenRowSixRegimeObservableRecovery.not_two_single_iff_iff_six_regimes
        hit).2 (Or.inl h)
    exact ⟨hs.1, hs.2.1, hsingle, hs.2.2⟩
  · rintro ⟨h1, h2, -, h4⟩
    exact (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.collapsedAlienRegime_ownerPaid_signature_iff
      hit).2 ⟨h1, h2, h4⟩

/-- ResidualUnpaidQuotientRegime owner-Paid two-iff signature. -/
theorem residualUnpaidQuotientRegime_ownerPaid_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidQuotientRegime c w ↔
      ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        QuotientUnique c := by
  constructor
  · intro h
    have hs := (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_signature_iff
      hit).1 h
    have hsingle : (Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w) :=
      (CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).2 (Or.inr (Or.inl h))
    exact ⟨hs.1, hs.2.1, hsingle, hs.2.2⟩
  · rintro ⟨h1, h2, -, h4⟩
    exact (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_signature_iff
      hit).2 ⟨h1, h2, h4⟩

/-- ResidualUnpaidAlienRegime owner-Paid two-iff signature. -/
theorem residualUnpaidAlienRegime_ownerPaid_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidAlienRegime c w ↔
      ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs := (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_signature_iff
      hit).1 h
    have hsingle : (Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w) :=
      (CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inl h)))
    exact ⟨hs.1, hs.2.1, hsingle, hs.2.2⟩
  · rintro ⟨h1, h2, -, h4⟩
    exact (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_signature_iff
      hit).2 ⟨h1, h2, h4⟩

/-- ResidualQuotientRegime owner-Paid two-iff signature. -/
theorem residualQuotientRegime_ownerPaid_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧
        RowOwnerPaid c w ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        QuotientUnique c := by
  constructor
  · intro h
    have hs := (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualQuotientRegime_ownerPaid_signature_iff
      hit).1 h
    have hsingle : (Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w) :=
      (CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inr h)))
    exact ⟨hs.1, hs.2.1, hsingle, hs.2.2⟩
  · rintro ⟨h1, h2, -, h4⟩
    exact (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualQuotientRegime_ownerPaid_signature_iff
      hit).2 ⟨h1, h2, h4⟩

/-- ResidualAlienRegime owner-Paid two-iff signature. -/
theorem residualAlienRegime_ownerPaid_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧
        RowOwnerPaid c w ∧
        ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs := (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualAlienRegime_ownerPaid_signature_iff
      hit).1 h
    have hsingle : ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) :=
      (CGSevenRowSixRegimeObservableRecovery.not_two_single_iff_iff_six_regimes
        hit).2 (Or.inr h)
    exact ⟨hs.1, hs.2.1, hsingle, hs.2.2⟩
  · rintro ⟨h1, h2, -, h4⟩
    exact (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualAlienRegime_ownerPaid_signature_iff
      hit).2 ⟨h1, h2, h4⟩

/-- Collapsed location together with failure of
row-owner Paid is impossible, at either two-iff
and quotient uniqueness status. -/
theorem collapsed_not_ownerPaid_twoIff_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧
        ¬ RowOwnerPaid c w) :=
  CGSevenRowSixRegimeOwnerPaidSignatureRecovery.collapsed_and_not_rowOwnerPaid_impossible
    hit

/-- Failure of row-owner Paid together with failure
of the two iff statements together is impossible. -/
theorem not_ownerPaid_not_twoIff_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧
        ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  rintro ⟨hnotpaid, hnotsingle⟩
  rcases (CGSevenRowSixRegimeObservableRecovery.not_two_single_iff_iff_six_regimes
      hit).1 hnotsingle with h | h
  · exact hnotpaid
      ((CGSevenRowSixRegimeOwnerPaidSignatureRecovery.collapsedAlienRegime_ownerPaid_signature_iff
        hit).1 h).2.1
  · exact hnotpaid
      ((CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualAlienRegime_ownerPaid_signature_iff
        hit).1 h).2.1

/-- Row-owner Paid and the two iff statements together
together with failure of quotient uniqueness is
impossible. -/
theorem ownerPaid_twoIff_not_quotient_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ QuotientUnique c) := by
  rintro ⟨hpaid, hsingle, hnotquot⟩
  rcases (CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
      hit).1 hsingle with h | h | h | h
  · exact hnotquot
      ((CGSevenRowSixRegimeOwnerPaidSignatureRecovery.collapsedQuotientRegime_ownerPaid_signature_iff
        hit).1 h).2.2
  · exact ((CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_signature_iff
      hit).1 h).2.1 hpaid
  · exact ((CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_signature_iff
      hit).1 h).2.1 hpaid
  · exact hnotquot
      ((CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualQuotientRegime_ownerPaid_signature_iff
        hit).1 h).2.2

/-- Row-owner Paid and quotient uniqueness together
with failure of the two iff statements together is
impossible. -/
theorem ownerPaid_not_twoIff_quotient_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧
        ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        QuotientUnique c) := by
  rintro ⟨-, hnotsingle, hquot⟩
  rcases (CGSevenRowSixRegimeObservableRecovery.not_two_single_iff_iff_six_regimes
      hit).1 hnotsingle with h | h
  · exact ((CGSevenRowSixRegimeOwnerPaidSignatureRecovery.collapsedAlienRegime_ownerPaid_signature_iff
      hit).1 h).2.2 hquot
  · exact ((CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualAlienRegime_ownerPaid_signature_iff
      hit).1 h).2.2 hquot

/-- The six owner-Paid two-iff signatures cover
every seven-row helper. -/
theorem ownerPaid_twoIff_signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧ RowOwnerPaid c w ∧
      ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      QuotientUnique c) ∨
    (CollapsedClass c w ∧ RowOwnerPaid c w ∧
      ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧ ¬ RowOwnerPaid c w ∧
      ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      QuotientUnique c) ∨
    (ResidualRow c w ∧ ¬ RowOwnerPaid c w ∧
      ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧ RowOwnerPaid c w ∧
      ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      QuotientUnique c) ∨
    (ResidualRow c w ∧ RowOwnerPaid c w ∧
      ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ QuotientUnique c) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_ownerPaid_twoIff_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_ownerPaid_twoIff_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_ownerPaid_twoIff_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_ownerPaid_twoIff_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_ownerPaid_twoIff_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_ownerPaid_twoIff_signature_iff
        hit).1 h.1)))))

#print axioms collapsedQuotientRegime_ownerPaid_twoIff_signature_iff
#print axioms collapsedAlienRegime_ownerPaid_twoIff_signature_iff
#print axioms residualUnpaidQuotientRegime_ownerPaid_twoIff_signature_iff
#print axioms residualUnpaidAlienRegime_ownerPaid_twoIff_signature_iff
#print axioms residualQuotientRegime_ownerPaid_twoIff_signature_iff
#print axioms residualAlienRegime_ownerPaid_twoIff_signature_iff
#print axioms collapsed_not_ownerPaid_twoIff_impossible
#print axioms not_ownerPaid_not_twoIff_impossible
#print axioms ownerPaid_twoIff_not_quotient_impossible
#print axioms ownerPaid_not_twoIff_quotient_impossible
#print axioms ownerPaid_twoIff_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery
