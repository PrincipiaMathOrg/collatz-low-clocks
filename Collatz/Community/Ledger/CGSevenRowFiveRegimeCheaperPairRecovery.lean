import Collatz.Community.Ledger.CGSevenRowFiveRegimePairRecovery
import Collatz.Community.Ledger.CGSevenRowRegimeTruthTable

/-! Cheaper-observable pair recovery for the five
named regimes of the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowFiveRegimePairRecovery`.  On a seven-row
helper, the strict price comparison together with
row-owner Paid status or with location recovers the
corresponding named regimes; no strict price
advantage with row owner not Paid is impossible, and
the strict comparison alone splits the five regimes
into the cheaper three and the quotient two.  Whether
quotient uniqueness holds, whether an unpaid-row or
alien witness is satisfiable, the necessity projection
over all 71 forms, and the unconditional full two iff
statements remain open. -/
namespace CollatzConjecture.CGSevenRowFiveRegimeCheaperPairRecovery
open Row314BatchPointed (Discounted weight)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualUnpaidRegime ResidualQuotientRegime
   ResidualAlienRegime)

/-- A strict price advantage with row owner Paid is
exactly an alien regime. -/
theorem cheaper_and_rowOwnerPaid_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ∧
        RowOwnerPaid c w) ↔
      CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w := by
  constructor
  · rintro ⟨hcheap, hpaid⟩
    exact (CGSevenRowFiveRegimePairRecovery.discounted_and_rowOwnerPaid_iff
      hit).1 ⟨(CGSevenRowRegimeTruthTable.discounted_iff_cheaper
        hit).2 hcheap, hpaid⟩
  · intro h
    obtain ⟨hdisc, hpaid⟩ :=
      (CGSevenRowFiveRegimePairRecovery.discounted_and_rowOwnerPaid_iff
        hit).2 h
    exact ⟨(CGSevenRowRegimeTruthTable.discounted_iff_cheaper
      hit).1 hdisc, hpaid⟩

/-- No strict price advantage with row owner Paid is
exactly a quotient regime. -/
theorem not_cheaper_and_rowOwnerPaid_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        RowOwnerPaid c w) ↔
      CollapsedQuotientRegime c w ∨
        ResidualQuotientRegime c w := by
  constructor
  · rintro ⟨hnotcheap, hpaid⟩
    exact (CGSevenRowFiveRegimePairRecovery.not_discounted_and_rowOwnerPaid_iff
      hit).1 ⟨(CGSevenRowRegimeTruthTable.not_discounted_iff_not_cheaper
        hit).2 hnotcheap, hpaid⟩
  · intro h
    obtain ⟨hnotdisc, hpaid⟩ :=
      (CGSevenRowFiveRegimePairRecovery.not_discounted_and_rowOwnerPaid_iff
        hit).2 h
    exact ⟨(CGSevenRowRegimeTruthTable.not_discounted_iff_not_cheaper
      hit).1 hnotdisc, hpaid⟩

/-- A strict price advantage with row owner not Paid
is exactly the residual unpaid regime. -/
theorem cheaper_and_not_rowOwnerPaid_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ RowOwnerPaid c w) ↔
      ResidualUnpaidRegime c w := by
  constructor
  · rintro ⟨hcheap, hnotpaid⟩
    have hdisc : Discounted c :=
      (CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit).2 hcheap
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact absurd hdisc h.1.2.2.1
    · exact absurd h.1.2.1 hnotpaid
    · exact h.1
    · exact absurd hdisc h.1.2.2.2
    · exact absurd h.1.2.1 hnotpaid
  · intro h
    exact ⟨(CGSevenRowRegimeTruthTable.discounted_iff_cheaper
      hit).1 h.2.2.2, h.2.1⟩

/-- No strict price advantage with row owner not Paid
is impossible on a seven-row helper. -/
theorem not_cheaper_and_not_rowOwnerPaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ RowOwnerPaid c w) := by
  rintro ⟨hnotcheap, hnotpaid⟩
  have hnotdisc : ¬ Discounted c :=
    (CGSevenRowRegimeTruthTable.not_discounted_iff_not_cheaper
      hit).2 hnotcheap
  rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
      hit with h | h | h | h | h
  · exact hnotpaid h.1.2.1
  · exact hnotdisc h.1.2.2.1
  · exact hnotdisc h.1.2.2.2
  · exact hnotpaid h.1.2.1
  · exact hnotdisc h.1.2.2.2

/-- A strict price advantage at collapsed location is
exactly the collapsed alien regime. -/
theorem cheaper_and_collapsed_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ∧
        CollapsedClass c w) ↔
      CollapsedAlienRegime c w := by
  constructor
  · rintro ⟨hcheap, hcoll⟩
    have hdisc : Discounted c :=
      (CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit).2 hcheap
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact absurd hdisc h.1.2.2.1
    · exact h.1
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll h.1.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll h.1.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll h.1.1).elim
  · intro h
    exact ⟨(CGSevenRowRegimeTruthTable.discounted_iff_cheaper
      hit).1 h.2.2.1, h.1⟩

/-- No strict price advantage at collapsed location
is exactly the collapsed quotient regime. -/
theorem not_cheaper_and_collapsed_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        CollapsedClass c w) ↔
      CollapsedQuotientRegime c w := by
  constructor
  · rintro ⟨hnotcheap, hcoll⟩
    have hnotdisc : ¬ Discounted c :=
      (CGSevenRowRegimeTruthTable.not_discounted_iff_not_cheaper
        hit).2 hnotcheap
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact h.1
    · exact absurd h.1.2.2.1 hnotdisc
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll h.1.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll h.1.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll h.1.1).elim
  · intro h
    exact ⟨(CGSevenRowRegimeTruthTable.not_discounted_iff_not_cheaper
      hit).1 h.2.2.1, h.1⟩

/-- A strict price advantage at residual location with
row owner Paid is exactly the residual alien regime. -/
theorem cheaper_and_residual_and_rowOwnerPaid_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ∧
        ResidualRow c w ∧ RowOwnerPaid c w) ↔
      ResidualAlienRegime c w := by
  constructor
  · rintro ⟨hcheap, hres, hpaid⟩
    have hdisc : Discounted c :=
      (CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit).2 hcheap
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h.1.1 hres).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h.1.1 hres).elim
    · exact absurd hpaid h.1.2.1
    · exact absurd hdisc h.1.2.2.2
    · exact h.1
  · intro h
    exact ⟨(CGSevenRowRegimeTruthTable.discounted_iff_cheaper
      hit).1 h.2.2.2, h.1, h.2.1⟩

/-- A strict price advantage at residual location with
row owner not Paid is exactly the residual unpaid
regime. -/
theorem cheaper_and_residual_and_not_rowOwnerPaid_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ∧
        ResidualRow c w ∧ ¬ RowOwnerPaid c w) ↔
      ResidualUnpaidRegime c w := by
  constructor
  · rintro ⟨hcheap, _hres, hnotpaid⟩
    exact (cheaper_and_not_rowOwnerPaid_iff hit).1 ⟨hcheap, hnotpaid⟩
  · intro h
    exact ⟨(CGSevenRowRegimeTruthTable.discounted_iff_cheaper
      hit).1 h.2.2.2, h.1, h.2.1⟩

/-- No strict price advantage at residual location is
exactly the residual quotient regime. -/
theorem not_cheaper_and_residual_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        ResidualRow c w) ↔
      ResidualQuotientRegime c w := by
  constructor
  · rintro ⟨hnotcheap, hres⟩
    have hnotdisc : ¬ Discounted c :=
      (CGSevenRowRegimeTruthTable.not_discounted_iff_not_cheaper
        hit).2 hnotcheap
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h.1.1 hres).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h.1.1 hres).elim
    · exact absurd h.1.2.2.2 hnotdisc
    · exact h.1
    · exact absurd h.1.2.2.2 hnotdisc
  · intro h
    exact ⟨(CGSevenRowRegimeTruthTable.not_discounted_iff_not_cheaper
      hit).1 h.2.2.2, h.1⟩

/-- A strict price advantage holds exactly in the
collapsed alien, residual unpaid, or residual alien
regime. -/
theorem cheaper_iff_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    weight c < weight (CGRowArithmetic.buyer w) ↔
      CollapsedAlienRegime c w ∨
        ResidualUnpaidRegime c w ∨
        ResidualAlienRegime c w := by
  constructor
  · intro hcheap
    have hdisc : Discounted c :=
      (CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit).2 hcheap
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact absurd hdisc h.1.2.2.1
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact absurd hdisc h.1.2.2.2
    · exact Or.inr (Or.inr h.1)
  · rintro (h | h | h)
    · exact (CGSevenRowRegimeTruthTable.discounted_iff_cheaper
        hit).1 h.2.2.1
    · exact (CGSevenRowRegimeTruthTable.discounted_iff_cheaper
        hit).1 h.2.2.2
    · exact (CGSevenRowRegimeTruthTable.discounted_iff_cheaper
        hit).1 h.2.2.2

/-- No strict price advantage holds exactly in a
quotient regime. -/
theorem not_cheaper_iff_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ weight c < weight (CGRowArithmetic.buyer w) ↔
      CollapsedQuotientRegime c w ∨
        ResidualQuotientRegime c w := by
  constructor
  · intro hnotcheap
    have hnotdisc : ¬ Discounted c :=
      (CGSevenRowRegimeTruthTable.not_discounted_iff_not_cheaper
        hit).2 hnotcheap
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact Or.inl h.1
    · exact absurd h.1.2.2.1 hnotdisc
    · exact absurd h.1.2.2.2 hnotdisc
    · exact Or.inr h.1
    · exact absurd h.1.2.2.2 hnotdisc
  · rintro (h | h)
    · exact (CGSevenRowRegimeTruthTable.not_discounted_iff_not_cheaper
        hit).1 h.2.2.1
    · exact (CGSevenRowRegimeTruthTable.not_discounted_iff_not_cheaper
        hit).1 h.2.2.2

#print axioms cheaper_and_rowOwnerPaid_iff
#print axioms not_cheaper_and_rowOwnerPaid_iff
#print axioms cheaper_and_not_rowOwnerPaid_iff
#print axioms not_cheaper_and_not_rowOwnerPaid_impossible
#print axioms cheaper_and_collapsed_iff
#print axioms not_cheaper_and_collapsed_iff
#print axioms cheaper_and_residual_and_rowOwnerPaid_iff
#print axioms cheaper_and_residual_and_not_rowOwnerPaid_iff
#print axioms not_cheaper_and_residual_iff
#print axioms cheaper_iff_regimes
#print axioms not_cheaper_iff_regimes

end CollatzConjecture.CGSevenRowFiveRegimeCheaperPairRecovery
