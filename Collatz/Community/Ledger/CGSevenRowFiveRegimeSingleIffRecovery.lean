import Collatz.Community.Ledger.CGSevenRowFiveRegimeLocationRecovery

/-! Single-iff recovery for the five named regimes of
the conditional discount test (notes n-2d3dd0019b,
n-43c0fecfba), continuing
`CGSevenRowFiveRegimeLocationRecovery`.  On a
seven-row helper an unpaid-row witness is exactly
the residual unpaid regime, no discount (equivalently
no strict price advantage) is exactly a quotient
regime, both single iff statements together hold
exactly outside the alien regimes, and a discount
with no unpaid-row witness is exactly an alien
regime.  Whether quotient uniqueness holds, whether
an unpaid-row or alien witness is satisfiable, the
necessity projection over all 71 forms, and the
unconditional full two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowFiveRegimeSingleIffRecovery
open Row314BatchPointed (Discounted weight)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualUnpaidRegime ResidualQuotientRegime
   ResidualAlienRegime)

/-- An unpaid-row witness is exactly the residual
unpaid regime. -/
theorem unpaidRow_iff_residualUnpaidRegime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CGWitnessSufficiency.UnpaidRow c w ↔
      ResidualUnpaidRegime c w := by
  constructor
  · intro hunpaid
    have hnotpaid :
        ¬ CGSevenRowOwnerPaid.RowOwnerPaid c w :=
      fun hpaid =>
        CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
          hpaid hunpaid
    exact
      (CGSevenRowFiveRegimeLocationRecovery.not_rowOwnerPaid_iff_residualUnpaidRegime
        hit).1 hnotpaid
  · intro hru
    exact hru.2.2.1

/-- No unpaid-row witness is exactly one of the
four regimes other than residual unpaid. -/
theorem not_unpaidRow_iff_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ CGWitnessSufficiency.UnpaidRow c w) ↔
      CollapsedQuotientRegime c w ∨
        CollapsedAlienRegime c w ∨
        ResidualQuotientRegime c w ∨
        ResidualAlienRegime c w := by
  constructor
  · intro hnotunpaid
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact absurd h.1.2.2.1 hnotunpaid
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
  · rintro (h | h | h | h)
    · exact CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        h.2.1
    · exact CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        h.2.1
    · exact CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        h.2.1
    · exact CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        h.2.1

/-- No discount is exactly a quotient regime,
collapsed or residual. -/
theorem not_discounted_iff_quotientRegimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ Discounted c) ↔
      CollapsedQuotientRegime c w ∨
        ResidualQuotientRegime c w := by
  constructor
  · intro hnotdisc
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact Or.inl h.1
    · exact absurd h.1.2.2.1 hnotdisc
    · exact absurd h.1.2.2.2 hnotdisc
    · exact Or.inr h.1
    · exact absurd h.1.2.2.2 hnotdisc
  · rintro (h | h)
    · exact h.2.2.1
    · exact h.2.2.2

/-- No strict price advantage is exactly a quotient
regime, collapsed or residual. -/
theorem not_cheaper_iff_quotientRegimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ weight c < weight (CGRowArithmetic.buyer w)) ↔
      CollapsedQuotientRegime c w ∨
        ResidualQuotientRegime c w := by
  rw [← CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]
  exact not_discounted_iff_quotientRegimes hit

/-- The cheaper single iff holds exactly outside
the alien regimes. -/
theorem cheaper_single_iff_iff_not_alienRegime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      ¬ (CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w) := by
  rw [← CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]
  exact
    CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
      hit

/-- Failure of the cheaper single iff is exactly
an alien regime. -/
theorem not_cheaper_single_iff_iff_alienRegime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w := by
  rw [← CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]
  exact
    CGSevenRowFiveRegimeLocationRecovery.not_discounted_single_iff_iff_alienRegime
      hit

/-- Both single iff statements together hold exactly
outside the alien regimes. -/
theorem two_single_iff_iff_not_alienRegime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      ¬ (CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w) := by
  constructor
  · intro hboth
    exact
      (CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
        hit).1 hboth.1
  · intro hnotalien
    exact ⟨
      (CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
        hit).2 hnotalien,
      (cheaper_single_iff_iff_not_alienRegime hit).2
        hnotalien⟩

/-- Failure of the two single iff statements together
is exactly an alien regime. -/
theorem not_two_single_iff_iff_alienRegime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ ((Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w))) ↔
      CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w := by
  constructor
  · intro hnotboth
    by_cases halien :
        CollapsedAlienRegime c w ∨ ResidualAlienRegime c w
    · exact halien
    · exact absurd
        ((two_single_iff_iff_not_alienRegime hit).2
          halien) hnotboth
  · intro halien hboth
    exact (two_single_iff_iff_not_alienRegime hit).1
      hboth halien

/-- A discount with no unpaid-row witness is exactly
an alien regime. -/
theorem discounted_and_not_unpaidRow_iff_alienRegime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) ↔
      CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w := by
  constructor
  · rintro ⟨hdisc, hnotunpaid⟩
    rcases
      (CGSevenRowFiveRegimeLocationRecovery.discounted_iff_alien_or_residualUnpaidRegime
        hit).1 hdisc with h | h | h
    · exact Or.inl h
    · exact absurd h.2.2.1 hnotunpaid
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨h.2.2.1,
        CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
          h.2.1⟩
    · exact ⟨h.2.2.2,
        CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
          h.2.1⟩

/-- A strict price advantage with no unpaid-row
witness is exactly an alien regime. -/
theorem cheaper_and_not_unpaidRow_iff_alienRegime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) ↔
      CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w := by
  rw [← CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]
  exact discounted_and_not_unpaidRow_iff_alienRegime hit

#print axioms unpaidRow_iff_residualUnpaidRegime
#print axioms not_unpaidRow_iff_regimes
#print axioms not_discounted_iff_quotientRegimes
#print axioms not_cheaper_iff_quotientRegimes
#print axioms cheaper_single_iff_iff_not_alienRegime
#print axioms not_cheaper_single_iff_iff_alienRegime
#print axioms two_single_iff_iff_not_alienRegime
#print axioms not_two_single_iff_iff_alienRegime
#print axioms discounted_and_not_unpaidRow_iff_alienRegime
#print axioms cheaper_and_not_unpaidRow_iff_alienRegime

end CollatzConjecture.CGSevenRowFiveRegimeSingleIffRecovery
