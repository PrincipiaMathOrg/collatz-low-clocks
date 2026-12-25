import Collatz.Community.Ledger.CGSevenRowFiveRegimeOwnerPaidCheaperSingleIffSignatureRecovery
import Collatz.Community.Ledger.CGSevenRowFiveRegimeTwoIffPairRecovery

/-! Owner-Paid two-iff three-observable
signature recovery for the five named regimes of
the conditional discount test (notes
n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowFiveRegimeOwnerPaidCheaperSingleIffSignatureRecovery` and `CGSevenRowFiveRegimeTwoIffPairRecovery`.
On a seven-row helper each named regime is
recovered from its full signature: location
(collapsed or residual), row-owner Paid status,
and whether both single iff statements together hold.  The five
signatures are distinct, they cover every
possibility, and the three remaining signature
combinations are impossible: a collapsed helper
always has row owner Paid, and a residual helper
with row owner not Paid always satisfies both
single iff statements together.  Whether quotient
uniqueness holds, whether an unpaid-row or alien
witness is satisfiable, the necessity projection
over all 71 forms, and the unconditional full
two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowFiveRegimeOwnerPaidTwoIffSignatureRecovery
open Row314BatchPointed (Discounted weight)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualUnpaidRegime ResidualQuotientRegime
   ResidualAlienRegime)

/-- Collapsed quotient signature: collapsed, row
owner Paid, two iff statements hold. -/
theorem collapsedQuotientRegime_ownerPaid_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧ RowOwnerPaid c w ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1,
      ((CGSevenRowFiveRegimeTwoIffPairRecovery.two_iff_and_collapsed_iff
        hit).2 h).1⟩
  · rintro ⟨hcoll, -, hsingle⟩
    exact (CGSevenRowFiveRegimeTwoIffPairRecovery.two_iff_and_collapsed_iff
      hit).1 ⟨hsingle, hcoll⟩

/-- Collapsed alien signature: collapsed, row
owner Paid, two iff statements fail together. -/
theorem collapsedAlienRegime_ownerPaid_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧ RowOwnerPaid c w ∧
        ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1,
      ((CGSevenRowFiveRegimeTwoIffPairRecovery.not_two_iff_and_collapsed_iff
        hit).2 h).1⟩
  · rintro ⟨hcoll, -, hnotsingle⟩
    exact (CGSevenRowFiveRegimeTwoIffPairRecovery.not_two_iff_and_collapsed_iff
      hit).1 ⟨hnotsingle, hcoll⟩

/-- Residual unpaid signature: residual, row
owner not Paid, two iff statements hold. -/
theorem residualUnpaidRegime_ownerPaid_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidRegime c w ↔
      ResidualRow c w ∧ ¬ RowOwnerPaid c w ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1,
      ((CGSevenRowFiveRegimeTwoIffPairRecovery.two_iff_and_not_rowOwnerPaid_iff
        hit).2 h).1⟩
  · rintro ⟨-, hnotpaid, hsingle⟩
    exact (CGSevenRowFiveRegimeTwoIffPairRecovery.two_iff_and_not_rowOwnerPaid_iff
      hit).1 ⟨hsingle, hnotpaid⟩

/-- Residual quotient signature: residual, row
owner Paid, two iff statements hold. -/
theorem residualQuotientRegime_ownerPaid_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧ RowOwnerPaid c w ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1,
      ((CGSevenRowFiveRegimeTwoIffPairRecovery.two_iff_and_rowOwnerPaid_iff
        hit).2 (Or.inr h)).1⟩
  · rintro ⟨hres, hpaid, hsingle⟩
    rcases (CGSevenRowFiveRegimeTwoIffPairRecovery.two_iff_and_rowOwnerPaid_iff
        hit).1 ⟨hsingle, hpaid⟩ with h | h
    · exact absurd hres
        (fun hr => CGResidualRowPartition.not_collapsed_and_residual
          h.1 hr)
    · exact h

/-- Residual alien signature: residual, row
owner Paid, two iff statements fail together. -/
theorem residualAlienRegime_ownerPaid_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧ RowOwnerPaid c w ∧
        ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1,
      ((CGSevenRowFiveRegimeTwoIffPairRecovery.not_two_iff_and_residual_iff
        hit).2 h).1⟩
  · rintro ⟨hres, -, hnotsingle⟩
    exact (CGSevenRowFiveRegimeTwoIffPairRecovery.not_two_iff_and_residual_iff
      hit).1 ⟨hnotsingle, hres⟩

/-- Collapsed location together with row owner
not Paid is impossible on a seven-row helper, at
either two-iff status. -/
theorem collapsed_not_ownerPaid_twoIff_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧ ¬ RowOwnerPaid c w) :=
  CGSevenRowFiveRegimeOwnerPaidCheaperSingleIffSignatureRecovery.collapsed_not_ownerPaid_cheaper_singleIff_impossible
    hit

/-- Residual location with row owner not Paid
and failure of the two iff statements together is
impossible on a seven-row helper. -/
theorem residual_not_ownerPaid_not_twoIff_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (ResidualRow c w ∧ ¬ RowOwnerPaid c w ∧
        ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  rintro ⟨-, hnotpaid, hnotsingle⟩
  exact CGSevenRowFiveRegimeTwoIffPairRecovery.not_two_iff_and_not_rowOwnerPaid_impossible
    hit ⟨hnotsingle, hnotpaid⟩

/-- The five signatures cover every seven-row
helper: one of the five signature conjunctions
always holds. -/
theorem ownerPaid_twoIff_signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧ RowOwnerPaid c w ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∨
    (CollapsedClass c w ∧ RowOwnerPaid c w ∧
        ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∨
    (ResidualRow c w ∧ ¬ RowOwnerPaid c w ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∨
    (ResidualRow c w ∧ RowOwnerPaid c w ∧
        ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) ∨
    (ResidualRow c w ∧ RowOwnerPaid c w ∧
        ¬ ((Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w))) := by
  rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
      hit with h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_ownerPaid_twoIff_signature_iff hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_ownerPaid_twoIff_signature_iff hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidRegime_ownerPaid_twoIff_signature_iff hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_ownerPaid_twoIff_signature_iff hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_ownerPaid_twoIff_signature_iff hit).1 h.1))))

#print axioms collapsedQuotientRegime_ownerPaid_twoIff_signature_iff
#print axioms collapsedAlienRegime_ownerPaid_twoIff_signature_iff
#print axioms residualUnpaidRegime_ownerPaid_twoIff_signature_iff
#print axioms residualQuotientRegime_ownerPaid_twoIff_signature_iff
#print axioms residualAlienRegime_ownerPaid_twoIff_signature_iff
#print axioms collapsed_not_ownerPaid_twoIff_impossible
#print axioms residual_not_ownerPaid_not_twoIff_impossible
#print axioms ownerPaid_twoIff_signature_cover

end CollatzConjecture.CGSevenRowFiveRegimeOwnerPaidTwoIffSignatureRecovery
