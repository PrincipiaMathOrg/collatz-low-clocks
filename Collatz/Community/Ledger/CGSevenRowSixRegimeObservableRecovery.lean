import Collatz.Community.Ledger.CGSevenRowSixRegimeSplit
import Collatz.Community.Ledger.CGSevenRowFiveRegimeSingleIffRecovery

/-! Observable recovery for the six regimes of the
conditional discount test (notes n-2d3dd0019b,
n-43c0fecfba), continuing
`CGSevenRowSixRegimeSplit` and
`CGSevenRowFiveRegimeSingleIffRecovery`.  On a
seven-row helper a strict price advantage holds
exactly in the four discounted regimes (collapsed
alien, the two residual unpaid subregimes, and
residual alien), while each single iff statement,
and the two together, hold exactly in the other
four regimes (collapsed quotient, the two residual
unpaid subregimes, and residual quotient); failure
of any of them is exactly a named alien regime,
collapsed or residual.  Whether quotient uniqueness
holds, whether an unpaid-row or alien witness is
satisfiable, the necessity projection over all 71
forms, and the unconditional full two iff
statements remain open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeObservableRecovery
open Row314BatchPointed (Discounted weight)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualQuotientRegime ResidualAlienRegime)
open CGSevenRowSixRegimeSplit
  (ResidualUnpaidQuotientRegime
   ResidualUnpaidAlienRegime)

/-- Avoiding the two named alien regimes is exactly
one of the other four regimes. -/
theorem not_namedAlien_iff_six_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ (CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w)) ↔
      CollapsedQuotientRegime c w ∨
        ResidualUnpaidQuotientRegime c w ∨
        ResidualUnpaidAlienRegime c w ∨
        ResidualQuotientRegime c w := by
  constructor
  · intro hnotalien
    rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
        hit with h | h | h | h | h | h
    · exact Or.inl h.1
    · exact absurd (Or.inl h.1) hnotalien
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
    · exact absurd (Or.inr h.1) hnotalien
  · rintro (h | h | h | h) halien
    · rcases halien with g | g
      · exact h.2.2.1 g.2.2.1
      · exact h.2.2.1 g.2.2.2
    · rcases halien with g | g
      · exact absurd h.1.2.2.1
          (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
            g.2.1)
      · exact absurd h.1.2.2.1
          (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
            g.2.1)
    · rcases halien with g | g
      · exact absurd h.1.2.2.1
          (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
            g.2.1)
      · exact absurd h.1.2.2.1
          (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
            g.2.1)
    · rcases halien with g | g
      · exact absurd g.2.2.1 h.2.2.2
      · exact absurd g.2.2.2 h.2.2.2

/-- A strict price advantage holds exactly in one
of the four discounted regimes. -/
theorem cheaper_iff_six_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    weight c < weight (CGRowArithmetic.buyer w) ↔
      CollapsedAlienRegime c w ∨
        ResidualUnpaidQuotientRegime c w ∨
        ResidualUnpaidAlienRegime c w ∨
        ResidualAlienRegime c w :=
  (CGSevenRowRegimeTruthTable.discounted_iff_cheaper
    hit).symm.trans
    (CGSevenRowSixRegimeSplit.discounted_iff_six_regimes
      hit)

/-- No strict price advantage holds exactly in a
quotient regime other than residual unpaid. -/
theorem not_cheaper_iff_six_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ weight c < weight (CGRowArithmetic.buyer w)) ↔
      CollapsedQuotientRegime c w ∨
        ResidualQuotientRegime c w :=
  (CGSevenRowRegimeTruthTable.not_discounted_iff_not_cheaper
    hit).symm.trans
    (CGSevenRowSixRegimeSplit.not_discounted_iff_six_regimes
      hit)

/-- The discounted single iff holds exactly in one
of the four regimes other than the named alien
regimes. -/
theorem discounted_single_iff_iff_six_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      CollapsedQuotientRegime c w ∨
        ResidualUnpaidQuotientRegime c w ∨
        ResidualUnpaidAlienRegime c w ∨
        ResidualQuotientRegime c w :=
  (CGSevenRowFiveRegimeLocationRecovery.discounted_single_iff_iff_not_alienRegime
    hit).trans
    (not_namedAlien_iff_six_regimes hit)

/-- Failure of the discounted single iff is exactly
a named alien regime. -/
theorem not_discounted_single_iff_iff_six_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w :=
  CGSevenRowFiveRegimeLocationRecovery.not_discounted_single_iff_iff_alienRegime
    hit

/-- The cheaper single iff holds exactly in one of
the four regimes other than the named alien
regimes. -/
theorem cheaper_single_iff_iff_six_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      CollapsedQuotientRegime c w ∨
        ResidualUnpaidQuotientRegime c w ∨
        ResidualUnpaidAlienRegime c w ∨
        ResidualQuotientRegime c w :=
  (CGSevenRowFiveRegimeSingleIffRecovery.cheaper_single_iff_iff_not_alienRegime
    hit).trans
    (not_namedAlien_iff_six_regimes hit)

/-- Failure of the cheaper single iff is exactly a
named alien regime. -/
theorem not_cheaper_single_iff_iff_six_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w :=
  CGSevenRowFiveRegimeSingleIffRecovery.not_cheaper_single_iff_iff_alienRegime
    hit

/-- Both single iff statements together hold exactly
in one of the four regimes other than the named
alien regimes. -/
theorem two_single_iff_iff_six_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      CollapsedQuotientRegime c w ∨
        ResidualUnpaidQuotientRegime c w ∨
        ResidualUnpaidAlienRegime c w ∨
        ResidualQuotientRegime c w :=
  (CGSevenRowFiveRegimeSingleIffRecovery.two_single_iff_iff_not_alienRegime
    hit).trans
    (not_namedAlien_iff_six_regimes hit)

/-- Failure of the two single iff statements together
is exactly a named alien regime. -/
theorem not_two_single_iff_iff_six_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ ((Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
      (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w))) ↔
      CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w :=
  CGSevenRowFiveRegimeSingleIffRecovery.not_two_single_iff_iff_alienRegime
    hit

#print axioms not_namedAlien_iff_six_regimes
#print axioms cheaper_iff_six_regimes
#print axioms not_cheaper_iff_six_regimes
#print axioms discounted_single_iff_iff_six_regimes
#print axioms not_discounted_single_iff_iff_six_regimes
#print axioms cheaper_single_iff_iff_six_regimes
#print axioms not_cheaper_single_iff_iff_six_regimes
#print axioms two_single_iff_iff_six_regimes
#print axioms not_two_single_iff_iff_six_regimes

end CollatzConjecture.CGSevenRowSixRegimeObservableRecovery
