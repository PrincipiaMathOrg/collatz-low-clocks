import Collatz.Community.Ledger.CGSevenRowSixRegimeOwnerPaidSignatureRecovery
import Collatz.Community.Ledger.CGSevenRowSixRegimeObservableRecovery

/-! Owner-Paid and cheaper signature recovery for
the six regimes of the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowSixRegimeOwnerPaidSignatureRecovery`
and `CGSevenRowSixRegimeObservableRecovery`.  On
a seven-row helper each of the six regimes is
recovered from its signature: location (collapsed
or residual), row-owner Paid status, strict price
advantage status, and quotient uniqueness status.
The six signatures are distinct and cover every
possibility; the remaining signature combinations
are impossible, grouped as: collapsed with failure
of row-owner Paid; residual unpaid without a strict
price advantage; row-owner Paid with both a strict
price advantage and quotient uniqueness; and no
strict price advantage without quotient uniqueness.
Whether quotient uniqueness holds, whether an
unpaid-row or alien witness is satisfiable, the
necessity projection over all 71 forms, and the
unconditional full two iff statements remain
open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperSignatureRecovery
open Row314BatchPointed (weight)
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

/-- CollapsedQuotientRegime owner-Paid and cheaper signature. -/
theorem collapsedQuotientRegime_ownerPaid_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧
        RowOwnerPaid c w ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        QuotientUnique c := by
  constructor
  · intro h
    have hs := (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.collapsedQuotientRegime_ownerPaid_signature_iff
      hit).1 h
    have hc : ¬ weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).2 (Or.inl h)
    exact ⟨hs.1, hs.2.1, hc, hs.2.2⟩
  · rintro ⟨h1, h2, -, h4⟩
    exact (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.collapsedQuotientRegime_ownerPaid_signature_iff
      hit).2 ⟨h1, h2, h4⟩

/-- CollapsedAlienRegime owner-Paid and cheaper signature. -/
theorem collapsedAlienRegime_ownerPaid_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧
        RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs := (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.collapsedAlienRegime_ownerPaid_signature_iff
      hit).1 h
    have hc : weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
        hit).2 (Or.inl h)
    exact ⟨hs.1, hs.2.1, hc, hs.2.2⟩
  · rintro ⟨h1, h2, -, h4⟩
    exact (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.collapsedAlienRegime_ownerPaid_signature_iff
      hit).2 ⟨h1, h2, h4⟩

/-- ResidualUnpaidQuotientRegime owner-Paid and cheaper signature. -/
theorem residualUnpaidQuotientRegime_ownerPaid_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidQuotientRegime c w ↔
      ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        QuotientUnique c := by
  constructor
  · intro h
    have hs := (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_signature_iff
      hit).1 h
    have hc : weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
        hit).2 (Or.inr (Or.inl h))
    exact ⟨hs.1, hs.2.1, hc, hs.2.2⟩
  · rintro ⟨h1, h2, -, h4⟩
    exact (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_signature_iff
      hit).2 ⟨h1, h2, h4⟩

/-- ResidualUnpaidAlienRegime owner-Paid and cheaper signature. -/
theorem residualUnpaidAlienRegime_ownerPaid_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidAlienRegime c w ↔
      ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs := (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_signature_iff
      hit).1 h
    have hc : weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inl h)))
    exact ⟨hs.1, hs.2.1, hc, hs.2.2⟩
  · rintro ⟨h1, h2, -, h4⟩
    exact (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_signature_iff
      hit).2 ⟨h1, h2, h4⟩

/-- ResidualQuotientRegime owner-Paid and cheaper signature. -/
theorem residualQuotientRegime_ownerPaid_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧
        RowOwnerPaid c w ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        QuotientUnique c := by
  constructor
  · intro h
    have hs := (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualQuotientRegime_ownerPaid_signature_iff
      hit).1 h
    have hc : ¬ weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).2 (Or.inr h)
    exact ⟨hs.1, hs.2.1, hc, hs.2.2⟩
  · rintro ⟨h1, h2, -, h4⟩
    exact (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualQuotientRegime_ownerPaid_signature_iff
      hit).2 ⟨h1, h2, h4⟩

/-- ResidualAlienRegime owner-Paid and cheaper signature. -/
theorem residualAlienRegime_ownerPaid_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧
        RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs := (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualAlienRegime_ownerPaid_signature_iff
      hit).1 h
    have hc : weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inr h)))
    exact ⟨hs.1, hs.2.1, hc, hs.2.2⟩
  · rintro ⟨h1, h2, -, h4⟩
    exact (CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualAlienRegime_ownerPaid_signature_iff
      hit).2 ⟨h1, h2, h4⟩

private theorem quotient_of_not_cheaper
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hcheap : ¬ weight c < weight (CGRowArithmetic.buyer w)) :
    QuotientUnique c := by
  rcases (CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
      hit).1 hcheap with h | h
  · exact ((CGSevenRowSixRegimeOwnerPaidSignatureRecovery.collapsedQuotientRegime_ownerPaid_signature_iff
      hit).1 h).2.2
  · exact ((CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualQuotientRegime_ownerPaid_signature_iff
      hit).1 h).2.2

/-- Collapsed location together with failure of
row-owner Paid is impossible, at either strict
price advantage and quotient uniqueness status. -/
theorem collapsed_not_ownerPaid_signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧
        ¬ RowOwnerPaid c w) :=
  CGSevenRowSixRegimeOwnerPaidSignatureRecovery.collapsed_and_not_rowOwnerPaid_impossible
    hit

/-- Residual location with failure of row-owner
Paid and no strict price advantage is impossible. -/
theorem residual_not_ownerPaid_not_cheaper_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w)) := by
  rintro ⟨hres, hnotpaid, hnotcheap⟩
  rcases (CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
      hit).1 hnotcheap with h | h
  · exact CGResidualRowPartition.not_collapsed_and_residual
      ((CGSevenRowSixRegimeOwnerPaidSignatureRecovery.collapsedQuotientRegime_ownerPaid_signature_iff
        hit).1 h).1 hres
  · exact hnotpaid
      ((CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualQuotientRegime_ownerPaid_signature_iff
        hit).1 h).2.1

/-- Row-owner Paid together with a strict price
advantage and quotient uniqueness is impossible. -/
theorem ownerPaid_cheaper_quotient_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        QuotientUnique c) := by
  rintro ⟨hpaid, hcheap, hquot⟩
  rcases (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
      hit).1 hcheap with h | h | h | h
  · exact ((CGSevenRowSixRegimeOwnerPaidSignatureRecovery.collapsedAlienRegime_ownerPaid_signature_iff
      hit).1 h).2.2 hquot
  · exact ((CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualUnpaidQuotientRegime_ownerPaid_signature_iff
      hit).1 h).2.1 hpaid
  · exact ((CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualUnpaidAlienRegime_ownerPaid_signature_iff
      hit).1 h).2.1 hpaid
  · exact ((CGSevenRowSixRegimeOwnerPaidSignatureRecovery.residualAlienRegime_ownerPaid_signature_iff
      hit).1 h).2.2 hquot

/-- No strict price advantage together with
failure of quotient uniqueness is impossible. -/
theorem not_cheaper_not_quotient_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ QuotientUnique c) := by
  rintro ⟨hnotcheap, hnotquot⟩
  exact hnotquot (quotient_of_not_cheaper hit hnotcheap)

/-- The six owner-Paid and cheaper signatures
cover every seven-row helper. -/
theorem ownerPaid_cheaper_signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧ RowOwnerPaid c w ∧
      ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
      QuotientUnique c) ∨
    (CollapsedClass c w ∧ RowOwnerPaid c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧ ¬ RowOwnerPaid c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      QuotientUnique c) ∨
    (ResidualRow c w ∧ ¬ RowOwnerPaid c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧ RowOwnerPaid c w ∧
      ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
      QuotientUnique c) ∨
    (ResidualRow c w ∧ RowOwnerPaid c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ¬ QuotientUnique c) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_ownerPaid_cheaper_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_ownerPaid_cheaper_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_ownerPaid_cheaper_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_ownerPaid_cheaper_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_ownerPaid_cheaper_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_ownerPaid_cheaper_signature_iff
        hit).1 h.1)))))

#print axioms collapsedQuotientRegime_ownerPaid_cheaper_signature_iff
#print axioms collapsedAlienRegime_ownerPaid_cheaper_signature_iff
#print axioms residualUnpaidQuotientRegime_ownerPaid_cheaper_signature_iff
#print axioms residualUnpaidAlienRegime_ownerPaid_cheaper_signature_iff
#print axioms residualQuotientRegime_ownerPaid_cheaper_signature_iff
#print axioms residualAlienRegime_ownerPaid_cheaper_signature_iff
#print axioms collapsed_not_ownerPaid_signature_impossible
#print axioms residual_not_ownerPaid_not_cheaper_impossible
#print axioms ownerPaid_cheaper_quotient_impossible
#print axioms not_cheaper_not_quotient_impossible
#print axioms ownerPaid_cheaper_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeOwnerPaidCheaperSignatureRecovery
