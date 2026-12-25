import Collatz.Community.Ledger.CGSevenRowOwnerPaidFiveRegimeDecision

/-! Observable decision table for the five named
regimes of the conditional discount test (notes
n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowOwnerPaidFiveRegimeDecision`.  On a
seven-row helper each named regime is recovered
from location (collapsed or residual), the
discount observable, and, in the residual
discounted case, row-owner Paid status.  Whether
quotient uniqueness holds, whether an unpaid-row
or alien witness is satisfiable, the necessity
projection over all 71 forms, and the unconditional
full two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowFiveRegimeObservable
open Row314BatchPointed (Discounted)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualUnpaidRegime ResidualQuotientRegime
   ResidualAlienRegime)

/-- The collapsed quotient regime is exactly
collapsed location with no discount. -/
theorem collapsedQuotientRegime_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧ ¬ Discounted c := by
  constructor
  · intro h
    exact ⟨h.1, h.2.2.1⟩
  · rintro ⟨hcoll, hnotdisc⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact h.1
    · exact absurd h.1.2.2.1 hnotdisc
    · exact (CGResidualRowPartition.not_collapsed_and_residual hcoll h.1.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual hcoll h.1.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual hcoll h.1.1).elim

/-- The collapsed alien regime is exactly
collapsed location with a discount. -/
theorem collapsedAlienRegime_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧ Discounted c := by
  constructor
  · intro h
    exact ⟨h.1, h.2.2.1⟩
  · rintro ⟨hcoll, hdisc⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact absurd hdisc h.1.2.2.1
    · exact h.1
    · exact (CGResidualRowPartition.not_collapsed_and_residual hcoll h.1.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual hcoll h.1.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual hcoll h.1.1).elim

/-- The residual unpaid regime is exactly residual
location, a discount, and row owner not Paid. -/
theorem residualUnpaidRegime_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidRegime c w ↔
      ResidualRow c w ∧ Discounted c ∧
        ¬ RowOwnerPaid c w := by
  constructor
  · intro h
    exact ⟨h.1, h.2.2.2, h.2.1⟩
  · rintro ⟨hres, hdisc, hnotpaid⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual h.1.1 hres).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual h.1.1 hres).elim
    · exact h.1
    · exact absurd h.1.2.1 hnotpaid
    · exact absurd h.1.2.1 hnotpaid

/-- The residual quotient regime is exactly
residual location with no discount. -/
theorem residualQuotientRegime_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧ ¬ Discounted c := by
  constructor
  · intro h
    exact ⟨h.1, h.2.2.2⟩
  · rintro ⟨hres, hnotdisc⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual h.1.1 hres).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual h.1.1 hres).elim
    · exact absurd h.1.2.2.2 hnotdisc
    · exact h.1
    · exact absurd h.1.2.2.2 hnotdisc

/-- The residual alien regime is exactly residual
location, a discount, and row owner Paid. -/
theorem residualAlienRegime_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧ Discounted c ∧
        RowOwnerPaid c w := by
  constructor
  · intro h
    exact ⟨h.1, h.2.2.2, h.2.1⟩
  · rintro ⟨hres, hdisc, hpaid⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual h.1.1 hres).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual h.1.1 hres).elim
    · exact absurd hpaid h.1.2.1
    · exact absurd hdisc h.1.2.2.2
    · exact h.1

/-- A quotient regime, collapsed or residual,
holds exactly when there is no discount. -/
theorem quotientRegime_iff_not_discounted
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedQuotientRegime c w ∨
      ResidualQuotientRegime c w) ↔
      ¬ Discounted c := by
  constructor
  · rintro (h | h)
    · exact h.2.2.1
    · exact h.2.2.2
  · intro hnotdisc
    exact CGSevenRowOwnerPaidFiveRegimeDecision.quotient_regime_of_not_discounted
      hit hnotdisc

/-- An alien regime, collapsed or residual, holds
exactly when there is a discount and the discounted
single iff fails. -/
theorem alienRegime_iff_discounted_and_not_single_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedAlienRegime c w ∨
      ResidualAlienRegime c w) ↔
      Discounted c ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · rintro (h | h)
    · refine ⟨h.2.2.1, ?_⟩
      intro hsingle
      exact CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        h.2.1 (hsingle.1 h.2.2.1)
    · refine ⟨h.2.2.2, ?_⟩
      intro hsingle
      exact CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        h.2.1 (hsingle.1 h.2.2.2)
  · rintro ⟨hdisc, hnotsingle⟩
    exact CGSevenRowOwnerPaidFiveRegimeDecision.alien_regime_of_discounted_and_not_single_iff
      hit hdisc hnotsingle

/-- The residual unpaid regime holds exactly when
there is a discount and the discounted single iff
holds. -/
theorem residualUnpaidRegime_iff_discounted_and_single_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidRegime c w ↔
      Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    exact ⟨h.2.2.2, ⟨fun _ => h.2.2.1, fun _ => h.2.2.2⟩⟩
  · rintro ⟨hdisc, hsingle⟩
    exact CGSevenRowOwnerPaidFiveRegimeDecision.residual_unpaid_regime_of_discounted_and_single_iff
      hit hdisc hsingle

#print axioms collapsedQuotientRegime_iff
#print axioms collapsedAlienRegime_iff
#print axioms residualUnpaidRegime_iff
#print axioms residualQuotientRegime_iff
#print axioms residualAlienRegime_iff
#print axioms quotientRegime_iff_not_discounted
#print axioms alienRegime_iff_discounted_and_not_single_iff
#print axioms residualUnpaidRegime_iff_discounted_and_single_iff

end CollatzConjecture.CGSevenRowFiveRegimeObservable
