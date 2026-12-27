import Collatz.Community.Ledger.CGSevenRowFiveRegimeCheaper

/-! Location recovery for the five named regimes of
the conditional discount test (notes n-2d3dd0019b,
n-43c0fecfba), continuing
`CGSevenRowFiveRegimeCheaper`.  On a seven-row helper
collapsed location is exactly the collapsed quotient
or collapsed alien regime, residual location is
exactly one of the three residual regimes, the two
locations are complementary, row-owner Paid status is
exactly failure of the residual unpaid regime, a
discount (equivalently a strict price advantage) is
exactly an alien or residual unpaid regime, and the
discounted single iff holds exactly outside the alien
regimes.  Whether quotient uniqueness holds, whether
an unpaid-row or alien witness is satisfiable, the
necessity projection over all 71 forms, and the
unconditional full two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowFiveRegimeLocationRecovery
open Row314BatchPointed (Discounted weight)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualUnpaidRegime ResidualQuotientRegime
   ResidualAlienRegime)

/-- Collapsed location is exactly a collapsed regime,
quotient or alien. -/
theorem collapsedClass_iff_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedClass c w ↔
      CollapsedQuotientRegime c w ∨
        CollapsedAlienRegime c w := by
  constructor
  · intro hcoll
    by_cases hdisc : Discounted c
    · exact Or.inr
        ((CGSevenRowFiveRegimeObservable.collapsedAlienRegime_iff
          hit).2 ⟨hcoll, hdisc⟩)
    · exact Or.inl
        ((CGSevenRowFiveRegimeObservable.collapsedQuotientRegime_iff
          hit).2 ⟨hcoll, hdisc⟩)
  · rintro (h | h)
    · exact h.1
    · exact h.1

/-- Residual location is exactly a residual regime:
unpaid, quotient, or alien. -/
theorem residualRow_iff_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualRow c w ↔
      ResidualUnpaidRegime c w ∨
        ResidualQuotientRegime c w ∨
        ResidualAlienRegime c w := by
  constructor
  · intro hres
    by_cases hdisc : Discounted c
    · by_cases hpaid : RowOwnerPaid c w
      · exact Or.inr (Or.inr
          ((CGSevenRowFiveRegimeObservable.residualAlienRegime_iff
            hit).2 ⟨hres, hdisc, hpaid⟩))
      · exact Or.inl
          ((CGSevenRowFiveRegimeObservable.residualUnpaidRegime_iff
            hit).2 ⟨hres, hdisc, hpaid⟩)
    · exact Or.inr (Or.inl
        ((CGSevenRowFiveRegimeObservable.residualQuotientRegime_iff
          hit).2 ⟨hres, hdisc⟩))
  · rintro (h | h | h)
    · exact h.1
    · exact h.1
    · exact h.1

/-- On a seven-row helper, collapsed location is
exactly failure of residual location. -/
theorem collapsedClass_iff_not_residualRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedClass c w ↔ ¬ ResidualRow c w := by
  constructor
  · intro hcoll hres
    exact CGResidualRowPartition.not_collapsed_and_residual
      hcoll hres
  · intro hnotres
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact h.1.1
    · exact h.1.1
    · exact absurd h.1.1 hnotres
    · exact absurd h.1.1 hnotres
    · exact absurd h.1.1 hnotres

/-- On a seven-row helper, residual location is
exactly failure of collapsed location. -/
theorem residualRow_iff_not_collapsedClass
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualRow c w ↔ ¬ CollapsedClass c w := by
  constructor
  · intro hres hcoll
    exact CGResidualRowPartition.not_collapsed_and_residual
      hcoll hres
  · intro hnotcoll
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact absurd h.1.1 hnotcoll
    · exact absurd h.1.1 hnotcoll
    · exact h.1.1
    · exact h.1.1
    · exact h.1.1

/-- Row-owner Paid status is exactly failure of the
residual unpaid regime. -/
theorem rowOwnerPaid_iff_not_residualUnpaidRegime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    RowOwnerPaid c w ↔ ¬ ResidualUnpaidRegime c w := by
  constructor
  · intro hpaid hru
    exact hru.2.1 hpaid
  · intro hnotru
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact h.1.2.1
    · exact h.1.2.1
    · exact absurd h.1 hnotru
    · exact h.1.2.1
    · exact h.1.2.1

/-- Failure of row-owner Paid status is exactly the
residual unpaid regime. -/
theorem not_rowOwnerPaid_iff_residualUnpaidRegime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ RowOwnerPaid c w) ↔ ResidualUnpaidRegime c w := by
  constructor
  · intro hnotpaid
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact absurd h.1.2.1 hnotpaid
    · exact absurd h.1.2.1 hnotpaid
    · exact h.1
    · exact absurd h.1.2.1 hnotpaid
    · exact absurd h.1.2.1 hnotpaid
  · intro hru
    exact hru.2.1

/-- A discount is exactly an alien regime or the
residual unpaid regime. -/
theorem discounted_iff_alien_or_residualUnpaidRegime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    Discounted c ↔
      CollapsedAlienRegime c w ∨
        ResidualUnpaidRegime c w ∨
        ResidualAlienRegime c w := by
  constructor
  · intro hdisc
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact absurd hdisc h.1.2.2.1
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact absurd hdisc h.1.2.2.2
    · exact Or.inr (Or.inr h.1)
  · rintro (h | h | h)
    · exact h.2.2.1
    · exact h.2.2.2
    · exact h.2.2.2

/-- A strict price advantage is exactly an alien
regime or the residual unpaid regime. -/
theorem cheaper_iff_alien_or_residualUnpaidRegime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    weight c < weight (CGRowArithmetic.buyer w) ↔
      CollapsedAlienRegime c w ∨
        ResidualUnpaidRegime c w ∨
        ResidualAlienRegime c w := by
  rw [← CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]
  exact discounted_iff_alien_or_residualUnpaidRegime hit

/-- The discounted single iff holds exactly outside
the alien regimes. -/
theorem discounted_single_iff_iff_not_alienRegime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      ¬ (CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w) := by
  constructor
  · intro hsingle halien
    rcases halien with h | h
    · exact CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        h.2.1 (hsingle.1 h.2.2.1)
    · exact CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        h.2.1 (hsingle.1 h.2.2.2)
  · intro hnotalien
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · have hnotunpaid :=
        CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
          h.1.2.1
      exact ⟨fun hd => absurd hd h.1.2.2.1,
        fun hu => absurd hu hnotunpaid⟩
    · exact absurd (Or.inl h.1) hnotalien
    · exact ⟨fun _ => h.1.2.2.1, fun _ => h.1.2.2.2⟩
    · have hnotunpaid :=
        CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
          h.1.2.1
      exact ⟨fun hd => absurd hd h.1.2.2.2,
        fun hu => absurd hu hnotunpaid⟩
    · exact absurd (Or.inr h.1) hnotalien

/-- Failure of the discounted single iff is exactly
an alien regime. -/
theorem not_discounted_single_iff_iff_alienRegime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w := by
  constructor
  · intro hnotsingle
    by_cases halien :
        CollapsedAlienRegime c w ∨ ResidualAlienRegime c w
    · exact halien
    · exact absurd
        ((discounted_single_iff_iff_not_alienRegime hit).2
          halien) hnotsingle
  · intro halien hsingle
    exact (discounted_single_iff_iff_not_alienRegime hit).1
      hsingle halien

#print axioms collapsedClass_iff_regimes
#print axioms residualRow_iff_regimes
#print axioms collapsedClass_iff_not_residualRow
#print axioms residualRow_iff_not_collapsedClass
#print axioms rowOwnerPaid_iff_not_residualUnpaidRegime
#print axioms not_rowOwnerPaid_iff_residualUnpaidRegime
#print axioms discounted_iff_alien_or_residualUnpaidRegime
#print axioms cheaper_iff_alien_or_residualUnpaidRegime
#print axioms discounted_single_iff_iff_not_alienRegime
#print axioms not_discounted_single_iff_iff_alienRegime

end CollatzConjecture.CGSevenRowFiveRegimeLocationRecovery
