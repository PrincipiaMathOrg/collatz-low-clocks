import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery
import Collatz.Community.Ledger.CGSevenRowSixRegimeObservableRecovery

/-! Owner-Paid, cheaper and two-iff signature
recovery for the six regimes of the conditional
discount test (notes n-2d3dd0019b, n-43c0fecfba),
continuing
`CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery`
and `CGSevenRowSixRegimeObservableRecovery`.  On a
seven-row helper each of the six regimes is
recovered from its signature: location (collapsed
or residual), row-owner Paid status, strict price
advantage status, whether both single iff
statements together hold, and quotient uniqueness
status.  The six signatures are distinct and cover
every possibility; the remaining signature
combinations are impossible, grouped as: collapsed
with failure of row-owner Paid; failure of
row-owner Paid together with no strict price
advantage, or with failure of the two iff
statements together; no strict price advantage
without quotient uniqueness; failure of the two
iff statements together with quotient uniqueness;
and row-owner Paid with both a strict price
advantage and the two iff statements together.
Whether quotient uniqueness holds, whether an
unpaid-row or alien witness is satisfiable, the
necessity projection over all 71 forms, and the
unconditional full two iff statements remain
open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery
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

/-- CollapsedQuotientRegime owner-Paid cheaper two-iff signature. -/
theorem collapsedQuotientRegime_ownerPaid_cheaper_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧
      RowOwnerPaid c w ∧
      ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
      ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.collapsedQuotientRegime_ownerPaid_twoIff_signature_iff
        hit).1 h
    have hcheap : ¬ (weight c < weight (CGRowArithmetic.buyer w)) :=
      (CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).2 (Or.inl h)
    exact ⟨hs.1, hs.2.1, hcheap, hs.2.2.1, hs.2.2.2⟩
  · rintro ⟨h1, h2, -, h4, h5⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.collapsedQuotientRegime_ownerPaid_twoIff_signature_iff
        hit).2 ⟨h1, h2, h4, h5⟩

/-- CollapsedAlienRegime owner-Paid cheaper two-iff signature. -/
theorem collapsedAlienRegime_ownerPaid_cheaper_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧
      RowOwnerPaid c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ¬ (((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∧
      ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.collapsedAlienRegime_ownerPaid_twoIff_signature_iff
        hit).1 h
    have hcheap : weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
        hit).2 (Or.inl h)
    exact ⟨hs.1, hs.2.1, hcheap, hs.2.2.1, hs.2.2.2⟩
  · rintro ⟨h1, h2, -, h4, h5⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.collapsedAlienRegime_ownerPaid_twoIff_signature_iff
        hit).2 ⟨h1, h2, h4, h5⟩

/-- ResidualUnpaidQuotientRegime owner-Paid cheaper two-iff signature. -/
theorem residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidQuotientRegime c w ↔
      ResidualRow c w ∧
      ¬ RowOwnerPaid c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_twoIff_signature_iff
        hit).1 h
    have hcheap : weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
        hit).2 (Or.inr (Or.inl h))
    exact ⟨hs.1, hs.2.1, hcheap, hs.2.2.1, hs.2.2.2⟩
  · rintro ⟨h1, h2, -, h4, h5⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_twoIff_signature_iff
        hit).2 ⟨h1, h2, h4, h5⟩

/-- ResidualUnpaidAlienRegime owner-Paid cheaper two-iff signature. -/
theorem residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidAlienRegime c w ↔
      ResidualRow c w ∧
      ¬ RowOwnerPaid c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_twoIff_signature_iff
        hit).1 h
    have hcheap : weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inl h)))
    exact ⟨hs.1, hs.2.1, hcheap, hs.2.2.1, hs.2.2.2⟩
  · rintro ⟨h1, h2, -, h4, h5⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_twoIff_signature_iff
        hit).2 ⟨h1, h2, h4, h5⟩

/-- ResidualQuotientRegime owner-Paid cheaper two-iff signature. -/
theorem residualQuotientRegime_ownerPaid_cheaper_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧
      RowOwnerPaid c w ∧
      ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
      ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
      QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.residualQuotientRegime_ownerPaid_twoIff_signature_iff
        hit).1 h
    have hcheap : ¬ (weight c < weight (CGRowArithmetic.buyer w)) :=
      (CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).2 (Or.inr h)
    exact ⟨hs.1, hs.2.1, hcheap, hs.2.2.1, hs.2.2.2⟩
  · rintro ⟨h1, h2, -, h4, h5⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.residualQuotientRegime_ownerPaid_twoIff_signature_iff
        hit).2 ⟨h1, h2, h4, h5⟩

/-- ResidualAlienRegime owner-Paid cheaper two-iff signature. -/
theorem residualAlienRegime_ownerPaid_cheaper_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧
      RowOwnerPaid c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ¬ (((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∧
      ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.residualAlienRegime_ownerPaid_twoIff_signature_iff
        hit).1 h
    have hcheap : weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inr h)))
    exact ⟨hs.1, hs.2.1, hcheap, hs.2.2.1, hs.2.2.2⟩
  · rintro ⟨h1, h2, -, h4, h5⟩
    exact
      (CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.residualAlienRegime_ownerPaid_twoIff_signature_iff
        hit).2 ⟨h1, h2, h4, h5⟩

/-- Collapsed location together with failure of
row-owner Paid is impossible, at either cheaper,
two-iff and quotient uniqueness status. -/
theorem collapsed_not_ownerPaid_ownerPaidCheaperTwoIff_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧
        ¬ RowOwnerPaid c w) :=
  CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.collapsed_not_ownerPaid_twoIff_impossible
    hit

/-- Failure of row-owner Paid together with no
strict price advantage is impossible. -/
theorem not_ownerPaid_not_cheaper_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w))) := by
  rintro ⟨hnotpaid, hnotcheap⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).1 hnotcheap with h | h
  · exact hnotpaid
      ((CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.collapsedQuotientRegime_ownerPaid_twoIff_signature_iff
        hit).1 h).2.1
  · exact hnotpaid
      ((CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.residualQuotientRegime_ownerPaid_twoIff_signature_iff
        hit).1 h).2.1

/-- Failure of row-owner Paid together with failure
of the two iff statements together is impossible. -/
theorem not_ownerPaid_not_twoIff_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ RowOwnerPaid c w ∧
        ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) :=
  CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.not_ownerPaid_not_twoIff_impossible
    hit

/-- No strict price advantage without quotient
uniqueness is impossible. -/
theorem not_cheaper_not_quotient_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
        ¬ QuotientUnique c) := by
  rintro ⟨hnotcheap, hnotquot⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).1 hnotcheap with h | h
  · exact hnotquot
      ((CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.collapsedQuotientRegime_ownerPaid_twoIff_signature_iff
        hit).1 h).2.2.2
  · exact hnotquot
      ((CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.residualQuotientRegime_ownerPaid_twoIff_signature_iff
        hit).1 h).2.2.2

/-- Failure of the two iff statements together
with quotient uniqueness is impossible. -/
theorem not_twoIff_quotient_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        QuotientUnique c) := by
  rintro ⟨hnottwo, hquot⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.not_two_single_iff_iff_six_regimes
        hit).1 hnottwo with h | h
  · exact
      ((CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.collapsedAlienRegime_ownerPaid_twoIff_signature_iff
        hit).1 h).2.2.2 hquot
  · exact
      ((CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.residualAlienRegime_ownerPaid_twoIff_signature_iff
        hit).1 h).2.2.2 hquot

/-- Row-owner Paid with both a strict price
advantage and the two iff statements together is
impossible. -/
theorem ownerPaid_cheaper_twoIff_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  rintro ⟨hpaid, hcheap, htwo⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).1 htwo with h | h | h | h
  · exact
      ((CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).2 (Or.inl h)) hcheap
  · exact
      ((CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_twoIff_signature_iff
        hit).1 h).2.1 hpaid
  · exact
      ((CGSevenRowSixRegimeOwnerPaidTwoIffSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_twoIff_signature_iff
        hit).1 h).2.1 hpaid
  · exact
      ((CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).2 (Or.inr h)) hcheap

/-- The six owner-Paid cheaper two-iff signatures
cover every seven-row helper. -/
theorem ownerPaid_cheaper_twoIff_signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧
        RowOwnerPaid c w ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        QuotientUnique c) ∨
    (CollapsedClass c w ∧
        RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∧
        ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        QuotientUnique c) ∨
    (ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧
        RowOwnerPaid c w ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        QuotientUnique c) ∨
    (ResidualRow c w ∧
        RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∧
        ¬ QuotientUnique c) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_ownerPaid_cheaper_twoIff_signature_iff
        hit).1 h.1)))))

#print axioms collapsedQuotientRegime_ownerPaid_cheaper_twoIff_signature_iff
#print axioms collapsedAlienRegime_ownerPaid_cheaper_twoIff_signature_iff
#print axioms residualUnpaidQuotientRegime_ownerPaid_cheaper_twoIff_signature_iff
#print axioms residualUnpaidAlienRegime_ownerPaid_cheaper_twoIff_signature_iff
#print axioms residualQuotientRegime_ownerPaid_cheaper_twoIff_signature_iff
#print axioms residualAlienRegime_ownerPaid_cheaper_twoIff_signature_iff
#print axioms collapsed_not_ownerPaid_ownerPaidCheaperTwoIff_impossible
#print axioms not_ownerPaid_not_cheaper_impossible
#print axioms not_ownerPaid_not_twoIff_impossible
#print axioms not_cheaper_not_quotient_impossible
#print axioms not_twoIff_quotient_impossible
#print axioms ownerPaid_cheaper_twoIff_impossible
#print axioms ownerPaid_cheaper_twoIff_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperTwoIffSignatureRecovery
