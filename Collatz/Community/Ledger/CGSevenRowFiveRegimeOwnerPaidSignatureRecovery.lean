import Collatz.Community.Ledger.CGSevenRowFiveRegimeCheaperSignatureRecovery
import Collatz.Community.Ledger.CGSevenRowOwnerPaidLocation
import Collatz.Community.Ledger.CGSevenRowObservableTrichotomy

/-! Owner-Paid three-observable signature recovery for the
five named regimes of the conditional discount
test (notes n-2d3dd0019b, n-43c0fecfba),
continuing
`CGSevenRowFiveRegimeCheaperSignatureRecovery`.  On a
seven-row helper each named regime is recovered
from its full signature: location (collapsed or
residual), row-owner Paid status, and Discounted
status.  The five signatures are distinct, they
cover every possibility, and the three remaining
signature combinations are impossible: a collapsed
helper always has row owner Paid, and a residual
helper with row owner not Paid is always
discounted.  Whether quotient uniqueness holds,
whether an unpaid-row or alien witness is
satisfiable, the necessity projection over all 71
forms, and the unconditional full two iff
statements remain open. -/
namespace CollatzConjecture.CGSevenRowFiveRegimeOwnerPaidSignatureRecovery
open Row314BatchPointed (Discounted)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualUnpaidRegime ResidualQuotientRegime
   ResidualAlienRegime)

/-- Collapsed quotient signature: collapsed, row
owner Paid, not discounted. -/
theorem collapsedQuotientRegime_ownerPaid_signature_iff
    {c w : ℕ} (_hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧ RowOwnerPaid c w ∧
        ¬ Discounted c := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · rintro ⟨hcoll, hpaid, hnotdisc⟩
    exact ⟨hcoll, hpaid, hnotdisc,
      ((CGSevenRowOwnerPaidLocation.collapsed_and_not_discounted_iff_quotientUnique).1
        ⟨hcoll, hnotdisc⟩).2.1⟩

/-- Collapsed alien signature: collapsed, row
owner Paid, discounted. -/
theorem collapsedAlienRegime_ownerPaid_signature_iff
    {c w : ℕ} (_hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧ RowOwnerPaid c w ∧
        Discounted c := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · rintro ⟨hcoll, hpaid, hdisc⟩
    exact ⟨hcoll, hpaid, hdisc,
      ((CGSevenRowOwnerPaidLocation.collapsed_and_discounted_iff_alien).1
        ⟨hcoll, hdisc⟩).2.1⟩

/-- Residual unpaid signature: residual, row
owner not Paid, discounted. -/
theorem residualUnpaidRegime_ownerPaid_signature_iff
    {c w : ℕ} (_hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidRegime c w ↔
      ResidualRow c w ∧ ¬ RowOwnerPaid c w ∧
        Discounted c := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  · rintro ⟨hres, hnotpaid, hdisc⟩
    exact ⟨hres, hnotpaid,
      (CGSevenRowOwnerPaidLocation.not_rowOwnerPaid_iff_residual_and_unpaidRow.1
        hnotpaid).2, hdisc⟩

/-- Residual quotient signature: residual, row
owner Paid, not discounted. -/
theorem residualQuotientRegime_ownerPaid_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧ RowOwnerPaid c w ∧
        ¬ Discounted c := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  · rintro ⟨hres, hpaid, hnotdisc⟩
    exact ⟨hres, hpaid,
      ((CGSevenRowObservableTrichotomy.quotientUnique_regime_iff_not_discounted
        hit).2 hnotdisc).1, hnotdisc⟩

/-- Residual alien signature: residual, row
owner Paid, discounted. -/
theorem residualAlienRegime_ownerPaid_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧ RowOwnerPaid c w ∧
        Discounted c := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  · rintro ⟨hres, hpaid, hdisc⟩
    exact ⟨hres, hpaid,
      ((CGSevenRowOwnerPaid.discounted_and_rowOwnerPaid_iff_alien_and_not_unpaidRow
        hit).1 ⟨hdisc, hpaid⟩).1, hdisc⟩

/-- Collapsed location together with row owner
not Paid is impossible on a seven-row helper, at
either Discounted status. -/
theorem collapsed_and_not_ownerPaid_impossible
    {c w : ℕ} (_hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧ ¬ RowOwnerPaid c w) := by
  rintro ⟨hcoll, hnotpaid⟩
  exact hnotpaid
    (CGSevenRowOwnerPaidLocation.rowOwnerPaid_of_collapsedClass
      hcoll)

/-- Residual location with row owner not Paid
and no discount is impossible on a seven-row
helper. -/
theorem residual_not_ownerPaid_not_discounted_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (ResidualRow c w ∧ ¬ RowOwnerPaid c w ∧
        ¬ Discounted c) := by
  rintro ⟨-, hnotpaid, hnotdisc⟩
  exact hnotdisc
    ((CGSevenRowOwnerPaidObservable.not_rowOwnerPaid_iff_discounted_and_single_iff
      hit).1 hnotpaid).1

/-- The five signatures cover every seven-row
helper: one of the five signature conjunctions
always holds. -/
theorem ownerPaid_signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧ RowOwnerPaid c w ∧
        ¬ Discounted c) ∨
    (CollapsedClass c w ∧ RowOwnerPaid c w ∧
        Discounted c) ∨
    (ResidualRow c w ∧ ¬ RowOwnerPaid c w ∧
        Discounted c) ∨
    (ResidualRow c w ∧ RowOwnerPaid c w ∧
        ¬ Discounted c) ∨
    (ResidualRow c w ∧ RowOwnerPaid c w ∧
        Discounted c) := by
  rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
      hit with h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_ownerPaid_signature_iff hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_ownerPaid_signature_iff hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidRegime_ownerPaid_signature_iff hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_ownerPaid_signature_iff hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_ownerPaid_signature_iff hit).1 h.1))))

#print axioms collapsedQuotientRegime_ownerPaid_signature_iff
#print axioms collapsedAlienRegime_ownerPaid_signature_iff
#print axioms residualUnpaidRegime_ownerPaid_signature_iff
#print axioms residualQuotientRegime_ownerPaid_signature_iff
#print axioms residualAlienRegime_ownerPaid_signature_iff
#print axioms collapsed_and_not_ownerPaid_impossible
#print axioms residual_not_ownerPaid_not_discounted_impossible
#print axioms ownerPaid_signature_cover

end CollatzConjecture.CGSevenRowFiveRegimeOwnerPaidSignatureRecovery
