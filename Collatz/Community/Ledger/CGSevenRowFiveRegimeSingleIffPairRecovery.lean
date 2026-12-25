import Collatz.Community.Ledger.CGSevenRowFiveRegimeCheaperPairRecovery
import Collatz.Community.Ledger.CGSevenRowFiveRegimeSingleIffRecovery

/-! Single-iff pair recovery for the five named
regimes of the conditional discount test (notes
n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowFiveRegimeCheaperPairRecovery`.  On a
seven-row helper, whether a single iff statement
holds, together with location or row-owner Paid
status, recovers the named regime(s); failure of a
single iff with row owner not Paid is impossible.
Whether quotient uniqueness holds, whether an
unpaid-row or alien witness is satisfiable, the
necessity projection over all 71 forms, and the
unconditional full two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowFiveRegimeSingleIffPairRecovery
open Row314BatchPointed (Discounted weight)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualUnpaidRegime ResidualQuotientRegime
   ResidualAlienRegime)

/-- The discounted single iff holding at collapsed location is exactly the collapsed quotient regime. -/
theorem discounted_single_iff_and_collapsed_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        CollapsedClass c w) ↔
      CollapsedQuotientRegime c w := by
  constructor
  · rintro ⟨hsingle, hcond⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact h.1
    · exact absurd (Or.inl h.1)
        ((CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
          hit).1 hsingle)
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcond h.1.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcond h.1.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcond h.1.1).elim
  · intro h
    exact ⟨((CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
          hit).2 (fun halien => halien.elim (fun g => h.2.2.1 g.2.2.1) (fun g => CGResidualRowPartition.not_collapsed_and_residual h.1 g.1))),
        h.1⟩

/-- Price form: The price single iff holding at collapsed location is exactly the collapsed quotient regime. -/
theorem cheaper_single_iff_and_collapsed_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        CollapsedClass c w) ↔
      CollapsedQuotientRegime c w := by
  rw [← CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]
  exact discounted_single_iff_and_collapsed_iff hit

/-- Failure of the discounted single iff at collapsed location is exactly the collapsed alien regime. -/
theorem not_discounted_single_iff_and_collapsed_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        CollapsedClass c w) ↔
      CollapsedAlienRegime c w := by
  constructor
  · rintro ⟨hnotsingle, hcond⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    ·
      exact False.elim (hnotsingle
        ((CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
          hit).2 (fun halien =>
          halien.elim (fun g => h.2.1 g)
            (fun g => h.2.2.2.2 g))))
    · exact h.1
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcond h.1.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcond h.1.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcond h.1.1).elim
  · intro h
    exact ⟨((CGSevenRowFiveRegimeLocationRecovery.not_discounted_single_iff_iff_alienRegime
          hit).2 (Or.inl h)),
        h.1⟩

/-- Price form: Failure of the price single iff at collapsed location is exactly the collapsed alien regime. -/
theorem not_cheaper_single_iff_and_collapsed_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        CollapsedClass c w) ↔
      CollapsedAlienRegime c w := by
  rw [← CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]
  exact not_discounted_single_iff_and_collapsed_iff hit

/-- The discounted single iff holding at residual location is exactly the residual unpaid or residual quotient regime. -/
theorem discounted_single_iff_and_residual_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        ResidualRow c w) ↔
      ResidualUnpaidRegime c w ∨
        ResidualQuotientRegime c w := by
  constructor
  · rintro ⟨hsingle, hcond⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h.1.1 hcond).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h.1.1 hcond).elim
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact absurd (Or.inr h.1)
        ((CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
          hit).1 hsingle)
  · rintro (h | h)
    · exact ⟨((CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
          hit).2 (fun halien => halien.elim (fun g => CGResidualRowPartition.not_collapsed_and_residual g.1 h.1) (fun g => h.2.1 g.2.1))),
        h.1⟩
    · exact ⟨((CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
          hit).2 (fun halien => halien.elim (fun g => CGResidualRowPartition.not_collapsed_and_residual g.1 h.1) (fun g => h.2.2.2 g.2.2.2))),
        h.1⟩

/-- Price form: The price single iff holding at residual location is exactly the residual unpaid or residual quotient regime. -/
theorem cheaper_single_iff_and_residual_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        ResidualRow c w) ↔
      ResidualUnpaidRegime c w ∨
        ResidualQuotientRegime c w := by
  rw [← CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]
  exact discounted_single_iff_and_residual_iff hit

/-- Failure of the discounted single iff at residual location is exactly the residual alien regime. -/
theorem not_discounted_single_iff_and_residual_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        ResidualRow c w) ↔
      ResidualAlienRegime c w := by
  constructor
  · rintro ⟨hnotsingle, hcond⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h.1.1 hcond).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h.1.1 hcond).elim
    ·
      exact False.elim (hnotsingle
        ((CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
          hit).2 (fun halien =>
          halien.elim (fun g => h.2.2.1 g)
            (fun g => h.2.2.2.2 g))))
    ·
      exact False.elim (hnotsingle
        ((CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
          hit).2 (fun halien =>
          halien.elim (fun g => h.2.2.1 g)
            (fun g => h.2.2.2.2 g))))
    · exact h.1
  · intro h
    exact ⟨((CGSevenRowFiveRegimeLocationRecovery.not_discounted_single_iff_iff_alienRegime
          hit).2 (Or.inr h)),
        h.1⟩

/-- Price form: Failure of the price single iff at residual location is exactly the residual alien regime. -/
theorem not_cheaper_single_iff_and_residual_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        ResidualRow c w) ↔
      ResidualAlienRegime c w := by
  rw [← CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]
  exact not_discounted_single_iff_and_residual_iff hit

/-- The discounted single iff holding with row owner Paid is exactly a quotient regime. -/
theorem discounted_single_iff_and_rowOwnerPaid_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        RowOwnerPaid c w) ↔
      CollapsedQuotientRegime c w ∨
        ResidualQuotientRegime c w := by
  constructor
  · rintro ⟨hsingle, hcond⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact Or.inl h.1
    · exact absurd (Or.inl h.1)
        ((CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
          hit).1 hsingle)
    · exact absurd hcond h.1.2.1
    · exact Or.inr h.1
    · exact absurd (Or.inr h.1)
        ((CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
          hit).1 hsingle)
  · rintro (h | h)
    · exact ⟨((CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
          hit).2 (fun halien => halien.elim (fun g => h.2.2.1 g.2.2.1) (fun g => CGResidualRowPartition.not_collapsed_and_residual h.1 g.1))),
        h.2.1⟩
    · exact ⟨((CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
          hit).2 (fun halien => halien.elim (fun g => CGResidualRowPartition.not_collapsed_and_residual g.1 h.1) (fun g => h.2.2.2 g.2.2.2))),
        h.2.1⟩

/-- Price form: The price single iff holding with row owner Paid is exactly a quotient regime. -/
theorem cheaper_single_iff_and_rowOwnerPaid_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        RowOwnerPaid c w) ↔
      CollapsedQuotientRegime c w ∨
        ResidualQuotientRegime c w := by
  rw [← CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]
  exact discounted_single_iff_and_rowOwnerPaid_iff hit

/-- The discounted single iff holding with row owner not Paid is exactly the residual unpaid regime. -/
theorem discounted_single_iff_and_not_rowOwnerPaid_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ RowOwnerPaid c w) ↔
      ResidualUnpaidRegime c w := by
  constructor
  · rintro ⟨hsingle, hcond⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact absurd h.1.2.1 hcond
    · exact absurd h.1.2.1 hcond
    · exact h.1
    · exact absurd h.1.2.1 hcond
    · exact absurd h.1.2.1 hcond
  · intro h
    exact ⟨((CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
          hit).2 (fun halien => halien.elim (fun g => CGResidualRowPartition.not_collapsed_and_residual g.1 h.1) (fun g => h.2.1 g.2.1))),
        h.2.1⟩

/-- Price form: The price single iff holding with row owner not Paid is exactly the residual unpaid regime. -/
theorem cheaper_single_iff_and_not_rowOwnerPaid_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ RowOwnerPaid c w) ↔
      ResidualUnpaidRegime c w := by
  rw [← CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]
  exact discounted_single_iff_and_not_rowOwnerPaid_iff hit

/-- Failure of the discounted single iff with row owner not Paid is impossible on a seven-row helper. -/
theorem not_discounted_single_iff_and_not_rowOwnerPaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ RowOwnerPaid c w) := by
  rintro ⟨hnotsingle, hnotpaid⟩
  rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
      hit with h | h | h | h | h
  · exact hnotpaid h.1.2.1
  · exact hnotpaid h.1.2.1
  · exact hnotsingle
      ((CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
        hit).2 (fun halien =>
        halien.elim (fun g => h.2.2.1 g)
          (fun g => h.2.2.2.2 g)))
  · exact hnotpaid h.1.2.1
  · exact hnotpaid h.1.2.1

/-- Failure of the cheaper single iff with row owner not Paid is impossible on a seven-row helper. -/
theorem not_cheaper_single_iff_and_not_rowOwnerPaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ RowOwnerPaid c w) := by
  rw [← CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]
  exact not_discounted_single_iff_and_not_rowOwnerPaid_impossible hit

#print axioms discounted_single_iff_and_collapsed_iff
#print axioms cheaper_single_iff_and_collapsed_iff
#print axioms not_discounted_single_iff_and_collapsed_iff
#print axioms not_cheaper_single_iff_and_collapsed_iff
#print axioms discounted_single_iff_and_residual_iff
#print axioms cheaper_single_iff_and_residual_iff
#print axioms not_discounted_single_iff_and_residual_iff
#print axioms not_cheaper_single_iff_and_residual_iff
#print axioms discounted_single_iff_and_rowOwnerPaid_iff
#print axioms cheaper_single_iff_and_rowOwnerPaid_iff
#print axioms discounted_single_iff_and_not_rowOwnerPaid_iff
#print axioms cheaper_single_iff_and_not_rowOwnerPaid_iff
#print axioms not_discounted_single_iff_and_not_rowOwnerPaid_impossible
#print axioms not_cheaper_single_iff_and_not_rowOwnerPaid_impossible

end CollatzConjecture.CGSevenRowFiveRegimeSingleIffPairRecovery
