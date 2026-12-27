import Collatz.Community.Ledger.CGSevenRowFiveRegimeSignatureRecovery
import Collatz.Community.Ledger.CGSevenRowFiveRegimeCheaper

/-! Cheaper-observable three-observable signature recovery for the
five named regimes of the conditional discount
test (notes n-2d3dd0019b, n-43c0fecfba),
continuing
`CGSevenRowFiveRegimeSignatureRecovery`.  On a
seven-row helper each named regime is recovered
from its full signature: location (collapsed or
residual), cheaper status, and cheaper
single-iff status.  The five signatures are
distinct, they cover every possibility, and the
three remaining signature combinations are
impossible.  Whether quotient uniqueness holds,
whether an unpaid-row or alien witness is
satisfiable, the necessity projection over all 71
forms, and the unconditional full two iff
statements remain open. -/
namespace CollatzConjecture.CGSevenRowFiveRegimeCheaperSignatureRecovery
open Row314BatchPointed (weight)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualUnpaidRegime ResidualQuotientRegime
   ResidualAlienRegime)

/-- Collapsed quotient signature: collapsed, not cheaper, single iff holds. -/
theorem collapsedQuotientRegime_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧ ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    obtain ⟨hcoll, hnotcheap⟩ :=
      (CGSevenRowFiveRegimeCheaper.collapsedQuotientRegime_iff_not_cheaper
        hit).1 h
    exact ⟨hcoll, hnotcheap,
      ((CGSevenRowFiveRegimeSingleIffPairRecovery.cheaper_single_iff_and_collapsed_iff
        hit).2 h).1⟩
  · rintro ⟨hcoll, hnotcheap, -⟩
    exact (CGSevenRowFiveRegimeCheaper.collapsedQuotientRegime_iff_not_cheaper
      hit).2 ⟨hcoll, hnotcheap⟩

/-- Collapsed alien signature: collapsed,
cheaper, single iff fails. -/
theorem collapsedAlienRegime_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧ weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    obtain ⟨hcoll, hcheap⟩ :=
      (CGSevenRowFiveRegimeCheaper.collapsedAlienRegime_iff_cheaper
        hit).1 h
    exact ⟨hcoll, hcheap,
      ((CGSevenRowFiveRegimeSingleIffPairRecovery.not_cheaper_single_iff_and_collapsed_iff
        hit).2 h).1⟩
  · rintro ⟨hcoll, hcheap, -⟩
    exact (CGSevenRowFiveRegimeCheaper.collapsedAlienRegime_iff_cheaper
      hit).2 ⟨hcoll, hcheap⟩

/-- Residual unpaid signature: residual,
cheaper, single iff holds. -/
theorem residualUnpaidRegime_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidRegime c w ↔
      ResidualRow c w ∧ weight c < weight (CGRowArithmetic.buyer w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    obtain ⟨hres, hcheap, -⟩ :=
      (CGSevenRowFiveRegimeCheaper.residualUnpaidRegime_iff_cheaper
        hit).1 h
    exact ⟨hres, hcheap,
      ((CGSevenRowFiveRegimeCheaper.residualUnpaidRegime_iff_cheaper_and_single_iff
        hit).1 h).2⟩
  · rintro ⟨-, hcheap, hsingle⟩
    exact (CGSevenRowFiveRegimeCheaper.residualUnpaidRegime_iff_cheaper_and_single_iff
      hit).2 ⟨hcheap, hsingle⟩

/-- Residual quotient signature: residual, not cheaper, single iff holds. -/
theorem residualQuotientRegime_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧ ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    obtain ⟨hres, hnotcheap⟩ :=
      (CGSevenRowFiveRegimeCheaper.residualQuotientRegime_iff_not_cheaper
        hit).1 h
    have hsingle :=
      ((CGSevenRowFiveRegimeSingleIffPairRecovery.cheaper_single_iff_and_residual_iff
        hit).2 (Or.inr h)).1
    exact ⟨hres, hnotcheap, hsingle⟩
  · rintro ⟨hres, hnotcheap, -⟩
    exact (CGSevenRowFiveRegimeCheaper.residualQuotientRegime_iff_not_cheaper
      hit).2 ⟨hres, hnotcheap⟩

/-- Residual alien signature: residual,
cheaper, single iff fails. -/
theorem residualAlienRegime_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧ weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    obtain ⟨hres, hcheap, -⟩ :=
      (CGSevenRowFiveRegimeCheaper.residualAlienRegime_iff_cheaper
        hit).1 h
    exact ⟨hres, hcheap,
      ((CGSevenRowFiveRegimeSingleIffPairRecovery.not_cheaper_single_iff_and_residual_iff
        hit).2 h).1⟩
  · rintro ⟨hres, -, hnotsingle⟩
    exact (CGSevenRowFiveRegimeSingleIffPairRecovery.not_cheaper_single_iff_and_residual_iff
      hit).1 ⟨hnotsingle, hres⟩

/-- Not cheaper together with failure of the
cheaper single iff is impossible on a
seven-row helper, at either location. -/
theorem not_cheaper_and_not_single_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) := by
  rintro ⟨hnotcheap, hnotsingle⟩
  rcases (CGSevenRowFiveRegimeCheaper.quotientRegime_iff_not_cheaper
      hit).2 hnotcheap with h | h
  · exact hnotsingle
      ((collapsedQuotientRegime_cheaper_signature_iff hit).1 h).2.2
  · exact hnotsingle
      ((residualQuotientRegime_cheaper_signature_iff hit).1 h).2.2

/-- Discount and the cheaper single iff
together at collapsed location is impossible on
a seven-row helper. -/
theorem cheaper_and_single_and_collapsed_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (weight c < weight (CGRowArithmetic.buyer w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CollapsedClass c w) := by
  rintro ⟨hcheap, hsingle, hcoll⟩
  have hru :=
    (CGSevenRowFiveRegimeCheaper.residualUnpaidRegime_iff_cheaper_and_single_iff
      hit).2 ⟨hcheap, hsingle⟩
  exact CGResidualRowPartition.not_collapsed_and_residual
    hcoll ((residualUnpaidRegime_cheaper_signature_iff hit).1 hru).1

/-- The five signatures cover every seven-row
helper: one of the five signature conjunctions
always holds. -/
theorem cheaper_signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧ ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∨
    (CollapsedClass c w ∧ weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∨
    (ResidualRow c w ∧ weight c < weight (CGRowArithmetic.buyer w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∨
    (ResidualRow c w ∧ ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∨
    (ResidualRow c w ∧ weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) := by
  rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
      hit with h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_cheaper_signature_iff hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_cheaper_signature_iff hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidRegime_cheaper_signature_iff hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_cheaper_signature_iff hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_cheaper_signature_iff hit).1 h.1))))

#print axioms collapsedQuotientRegime_cheaper_signature_iff
#print axioms collapsedAlienRegime_cheaper_signature_iff
#print axioms residualUnpaidRegime_cheaper_signature_iff
#print axioms residualQuotientRegime_cheaper_signature_iff
#print axioms residualAlienRegime_cheaper_signature_iff
#print axioms not_cheaper_and_not_single_impossible
#print axioms cheaper_and_single_and_collapsed_impossible
#print axioms cheaper_signature_cover

end CollatzConjecture.CGSevenRowFiveRegimeCheaperSignatureRecovery
