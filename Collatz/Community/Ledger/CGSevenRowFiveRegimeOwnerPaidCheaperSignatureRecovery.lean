import Collatz.Community.Ledger.CGSevenRowFiveRegimeOwnerPaidSignatureRecovery
import Collatz.Community.Ledger.CGSevenRowFiveRegimeCheaper

/-! Cheaper owner-Paid three-observable signature
recovery for the five named regimes of the
conditional discount test (notes n-2d3dd0019b,
n-43c0fecfba), continuing
`CGSevenRowFiveRegimeOwnerPaidSignatureRecovery`.
On a seven-row helper each named regime is
recovered from its full signature: location
(collapsed or residual), row-owner Paid status,
and strict cheapness against the buyer.  The five
signatures are distinct, they cover every
possibility, and the three remaining signature
combinations are impossible: a collapsed helper
always has row owner Paid, and a residual helper
with row owner not Paid is always cheaper.
Whether quotient uniqueness holds, whether an
unpaid-row or alien witness is satisfiable, the
necessity projection over all 71 forms, and the
unconditional full two iff statements remain
open. -/
namespace CollatzConjecture.CGSevenRowFiveRegimeOwnerPaidCheaperSignatureRecovery
open Row314BatchPointed (weight)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualUnpaidRegime ResidualQuotientRegime
   ResidualAlienRegime)

/-- Collapsed quotient signature: collapsed, row
owner Paid, not cheaper. -/
theorem collapsedQuotientRegime_ownerPaid_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧ RowOwnerPaid c w ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1,
      ((CGSevenRowFiveRegimeCheaper.collapsedQuotientRegime_iff_not_cheaper
        hit).1 h).2⟩
  · rintro ⟨hcoll, -, hnotcheap⟩
    exact (CGSevenRowFiveRegimeCheaper.collapsedQuotientRegime_iff_not_cheaper
      hit).2 ⟨hcoll, hnotcheap⟩

/-- Collapsed alien signature: collapsed, row
owner Paid, cheaper. -/
theorem collapsedAlienRegime_ownerPaid_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1,
      ((CGSevenRowFiveRegimeCheaper.collapsedAlienRegime_iff_cheaper
        hit).1 h).2⟩
  · rintro ⟨hcoll, -, hcheap⟩
    exact (CGSevenRowFiveRegimeCheaper.collapsedAlienRegime_iff_cheaper
      hit).2 ⟨hcoll, hcheap⟩

/-- Residual unpaid signature: residual, row
owner not Paid, cheaper. -/
theorem residualUnpaidRegime_ownerPaid_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidRegime c w ↔
      ResidualRow c w ∧ ¬ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1,
      ((CGSevenRowFiveRegimeCheaper.residualUnpaidRegime_iff_cheaper
        hit).1 h).2.1⟩
  · rintro ⟨hres, hnotpaid, hcheap⟩
    exact (CGSevenRowFiveRegimeCheaper.residualUnpaidRegime_iff_cheaper
      hit).2 ⟨hres, hcheap, hnotpaid⟩

/-- Residual quotient signature: residual, row
owner Paid, not cheaper. -/
theorem residualQuotientRegime_ownerPaid_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧ RowOwnerPaid c w ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1,
      ((CGSevenRowFiveRegimeCheaper.residualQuotientRegime_iff_not_cheaper
        hit).1 h).2⟩
  · rintro ⟨hres, -, hnotcheap⟩
    exact (CGSevenRowFiveRegimeCheaper.residualQuotientRegime_iff_not_cheaper
      hit).2 ⟨hres, hnotcheap⟩

/-- Residual alien signature: residual, row
owner Paid, cheaper. -/
theorem residualAlienRegime_ownerPaid_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1,
      ((CGSevenRowFiveRegimeCheaper.residualAlienRegime_iff_cheaper
        hit).1 h).2.1⟩
  · rintro ⟨hres, hpaid, hcheap⟩
    exact (CGSevenRowFiveRegimeCheaper.residualAlienRegime_iff_cheaper
      hit).2 ⟨hres, hcheap, hpaid⟩

/-- Collapsed location together with row owner
not Paid is impossible on a seven-row helper, at
either cheapness status. -/
theorem collapsed_not_ownerPaid_cheaper_impossible
    {c w : ℕ} (_hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧ ¬ RowOwnerPaid c w) := by
  rintro ⟨hcoll, hnotpaid⟩
  exact hnotpaid
    (CGSevenRowOwnerPaidLocation.rowOwnerPaid_of_collapsedClass
      hcoll)

/-- Residual location with row owner not Paid
and no strict cheapness is impossible on a
seven-row helper. -/
theorem residual_not_ownerPaid_not_cheaper_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (ResidualRow c w ∧ ¬ RowOwnerPaid c w ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w)) := by
  rintro ⟨-, hnotpaid, hnotcheap⟩
  exact hnotcheap
    ((CGSevenRowOwnerPaidObservable.not_rowOwnerPaid_iff_cheaper_and_single_iff
      hit).1 hnotpaid).1

/-- The five signatures cover every seven-row
helper: one of the five signature conjunctions
always holds. -/
theorem ownerPaid_cheaper_signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧ RowOwnerPaid c w ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w)) ∨
    (CollapsedClass c w ∧ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w)) ∨
    (ResidualRow c w ∧ ¬ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w)) ∨
    (ResidualRow c w ∧ RowOwnerPaid c w ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w)) ∨
    (ResidualRow c w ∧ RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w)) := by
  rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
      hit with h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_ownerPaid_cheaper_signature_iff hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_ownerPaid_cheaper_signature_iff hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidRegime_ownerPaid_cheaper_signature_iff hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_ownerPaid_cheaper_signature_iff hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_ownerPaid_cheaper_signature_iff hit).1 h.1))))

#print axioms collapsedQuotientRegime_ownerPaid_cheaper_signature_iff
#print axioms collapsedAlienRegime_ownerPaid_cheaper_signature_iff
#print axioms residualUnpaidRegime_ownerPaid_cheaper_signature_iff
#print axioms residualQuotientRegime_ownerPaid_cheaper_signature_iff
#print axioms residualAlienRegime_ownerPaid_cheaper_signature_iff
#print axioms collapsed_not_ownerPaid_cheaper_impossible
#print axioms residual_not_ownerPaid_not_cheaper_impossible
#print axioms ownerPaid_cheaper_signature_cover

end CollatzConjecture.CGSevenRowFiveRegimeOwnerPaidCheaperSignatureRecovery
