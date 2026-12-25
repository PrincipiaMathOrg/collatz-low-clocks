import Collatz.Community.Ledger.CGSevenRowFiveRegimeObservable
import Collatz.Community.Ledger.CGSevenRowRegimeTruthTable

/-! Cheaper-observable decision table for the five
named regimes of the conditional discount test (notes
n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowFiveRegimeObservable`.  Replacing the
discount observable by the strict price comparison
recovers each named regime from location and, in the
residual cheaper case, row-owner Paid status.  Whether
quotient uniqueness holds, whether an unpaid-row or
alien witness is satisfiable, the necessity projection
over all 71 forms, and the unconditional full two iff
statements remain open. -/
namespace CollatzConjecture.CGSevenRowFiveRegimeCheaper
open Row314BatchPointed (weight)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualUnpaidRegime ResidualQuotientRegime
   ResidualAlienRegime)

/-- The collapsed quotient regime is exactly collapsed
location with no strict price advantage. -/
theorem collapsedQuotientRegime_iff_not_cheaper
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w) := by
  rw [CGSevenRowFiveRegimeObservable.collapsedQuotientRegime_iff hit,
    CGSevenRowRegimeTruthTable.not_discounted_iff_not_cheaper hit]

/-- The collapsed alien regime is exactly collapsed
location with a strict price advantage. -/
theorem collapsedAlienRegime_iff_cheaper
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧
        weight c < weight (CGRowArithmetic.buyer w) := by
  rw [CGSevenRowFiveRegimeObservable.collapsedAlienRegime_iff hit,
    CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]

/-- The residual unpaid regime is exactly residual
location, a strict price advantage, and row owner
not Paid. -/
theorem residualUnpaidRegime_iff_cheaper
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidRegime c w ↔
      ResidualRow c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ RowOwnerPaid c w := by
  rw [CGSevenRowFiveRegimeObservable.residualUnpaidRegime_iff hit,
    CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]

/-- The residual quotient regime is exactly residual
location with no strict price advantage. -/
theorem residualQuotientRegime_iff_not_cheaper
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w) := by
  rw [CGSevenRowFiveRegimeObservable.residualQuotientRegime_iff hit,
    CGSevenRowRegimeTruthTable.not_discounted_iff_not_cheaper hit]

/-- The residual alien regime is exactly residual
location, a strict price advantage, and row owner
Paid. -/
theorem residualAlienRegime_iff_cheaper
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        RowOwnerPaid c w := by
  rw [CGSevenRowFiveRegimeObservable.residualAlienRegime_iff hit,
    CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]

/-- A quotient regime, collapsed or residual, holds
exactly when there is no strict price advantage. -/
theorem quotientRegime_iff_not_cheaper
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedQuotientRegime c w ∨
      ResidualQuotientRegime c w) ↔
      ¬ weight c < weight (CGRowArithmetic.buyer w) := by
  rw [CGSevenRowFiveRegimeObservable.quotientRegime_iff_not_discounted hit,
    CGSevenRowRegimeTruthTable.not_discounted_iff_not_cheaper hit]

/-- An alien regime, collapsed or residual, holds
exactly when there is a strict price advantage and
the cheaper single iff fails. -/
theorem alienRegime_iff_cheaper_and_not_single_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedAlienRegime c w ∨
      ResidualAlienRegime c w) ↔
      weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    have hdisc :=
      (CGSevenRowFiveRegimeObservable.alienRegime_iff_discounted_and_not_single_iff
        hit).1 h
    refine ⟨(CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit).1
      hdisc.1, ?_⟩
    intro hsingle
    exact hdisc.2 ⟨fun hd =>
      hsingle.1 ((CGSevenRowRegimeTruthTable.discounted_iff_cheaper
        hit).1 hd), fun hu =>
      (CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit).2
        (hsingle.2 hu)⟩
  · rintro ⟨hcheap, hnotsingle⟩
    apply (CGSevenRowFiveRegimeObservable.alienRegime_iff_discounted_and_not_single_iff
      hit).2
    refine ⟨(CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit).2
      hcheap, ?_⟩
    intro hsingle
    exact hnotsingle ⟨fun hc =>
      hsingle.1 ((CGSevenRowRegimeTruthTable.discounted_iff_cheaper
        hit).2 hc), fun hu =>
      (CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit).1
        (hsingle.2 hu)⟩

/-- The residual unpaid regime holds exactly when
there is a strict price advantage and the cheaper
single iff holds. -/
theorem residualUnpaidRegime_iff_cheaper_and_single_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidRegime c w ↔
      weight c < weight (CGRowArithmetic.buyer w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    have hdisc :=
      (CGSevenRowFiveRegimeObservable.residualUnpaidRegime_iff_discounted_and_single_iff
        hit).1 h
    exact ⟨(CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit).1
      hdisc.1, ⟨fun _ => hdisc.2.1 hdisc.1, fun hu =>
      (CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit).1
        (hdisc.2.2 hu)⟩⟩
  · rintro ⟨hcheap, hsingle⟩
    apply (CGSevenRowFiveRegimeObservable.residualUnpaidRegime_iff_discounted_and_single_iff
      hit).2
    exact ⟨(CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit).2
      hcheap, ⟨fun _ => hsingle.1 hcheap, fun hu =>
      (CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit).2
        (hsingle.2 hu)⟩⟩

#print axioms collapsedQuotientRegime_iff_not_cheaper
#print axioms collapsedAlienRegime_iff_cheaper
#print axioms residualUnpaidRegime_iff_cheaper
#print axioms residualQuotientRegime_iff_not_cheaper
#print axioms residualAlienRegime_iff_cheaper
#print axioms quotientRegime_iff_not_cheaper
#print axioms alienRegime_iff_cheaper_and_not_single_iff
#print axioms residualUnpaidRegime_iff_cheaper_and_single_iff

end CollatzConjecture.CGSevenRowFiveRegimeCheaper
