import Collatz.Community.Ledger.CGSevenRowOwnerPaidDecision

/-! Row-owner Paid form of the single-iff and two-iff regime
criteria for the conditional discount test (notes n-2d3dd0019b,
n-43c0fecfba), continuing `CGSevenRowOwnerPaidDecision`.  Row-owner
Paid is exactly the absence of an unpaid-row witness, so each
single iff statement, and the pair of them, holds exactly when
the row owner is not Paid or quotient uniqueness holds; failure
of either single iff, equivalently of the pair, is exactly
row-owner Paid together with failure of quotient uniqueness.
Whether quotient uniqueness holds, whether an unpaid-row or alien
witness is satisfiable, the necessity projection over all 71
forms, and the unconditional full two iff statements remain
open. -/
namespace CollatzConjecture.CGSevenRowOwnerPaidIffRegime
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGSevenRowOwnerPaid (RowOwnerPaid)

/-- Row owner not Paid is exactly an unpaid-row witness. -/
theorem not_rowOwnerPaid_iff_unpaidRow {c w : ℕ} :
    ¬ RowOwnerPaid c w ↔ CGWitnessSufficiency.UnpaidRow c w := by
  rw [CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow, not_not]

/-- The Discounted single iff holds exactly when the row owner
is not Paid or quotient uniqueness holds. -/
theorem discounted_single_iff_iff_not_rowOwnerPaid_or_quotientUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ↔
      ¬ RowOwnerPaid c w ∨ QuotientUnique c := by
  rw [CGSevenRowRegimeDecision.discounted_single_iff_iff_unpaid_or_quotientUnique
    hit, ← not_rowOwnerPaid_iff_unpaidRow]

/-- The cheaper single iff holds exactly when the row owner
is not Paid or quotient uniqueness holds. -/
theorem cheaper_single_iff_iff_not_rowOwnerPaid_or_quotientUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      ¬ RowOwnerPaid c w ∨ QuotientUnique c := by
  rw [CGSevenRowRegimeDecision.cheaper_single_iff_iff_unpaid_or_quotientUnique
    hit, ← not_rowOwnerPaid_iff_unpaidRow]

/-- Both single iff statements together hold exactly when the
row owner is not Paid or quotient uniqueness holds. -/
theorem two_iff_iff_not_rowOwnerPaid_or_quotientUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
      (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      ¬ RowOwnerPaid c w ∨ QuotientUnique c := by
  rw [CGSevenRowTwoIffAlien.two_iff_iff_quotientUnique_or_unpaidRow hit,
    ← not_rowOwnerPaid_iff_unpaidRow, or_comm]

/-- Failure of the Discounted single iff is exactly row-owner
Paid with failure of quotient uniqueness. -/
theorem not_discounted_single_iff_iff_rowOwnerPaid_and_not_quotientUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ↔
      RowOwnerPaid c w ∧ ¬ QuotientUnique c := by
  rw [discounted_single_iff_iff_not_rowOwnerPaid_or_quotientUnique hit,
    not_or, not_not]

/-- Failure of the cheaper single iff is exactly row-owner
Paid with failure of quotient uniqueness. -/
theorem not_cheaper_single_iff_iff_rowOwnerPaid_and_not_quotientUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      RowOwnerPaid c w ∧ ¬ QuotientUnique c := by
  rw [cheaper_single_iff_iff_not_rowOwnerPaid_or_quotientUnique hit,
    not_or, not_not]

/-- Failure of the pair of single iff statements is exactly
row-owner Paid with failure of quotient uniqueness. -/
theorem not_two_iff_iff_rowOwnerPaid_and_not_quotientUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
      (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      RowOwnerPaid c w ∧ ¬ QuotientUnique c := by
  rw [two_iff_iff_not_rowOwnerPaid_or_quotientUnique hit,
    not_or, not_not]

#print axioms not_rowOwnerPaid_iff_unpaidRow
#print axioms discounted_single_iff_iff_not_rowOwnerPaid_or_quotientUnique
#print axioms cheaper_single_iff_iff_not_rowOwnerPaid_or_quotientUnique
#print axioms two_iff_iff_not_rowOwnerPaid_or_quotientUnique
#print axioms not_discounted_single_iff_iff_rowOwnerPaid_and_not_quotientUnique
#print axioms not_cheaper_single_iff_iff_rowOwnerPaid_and_not_quotientUnique
#print axioms not_two_iff_iff_rowOwnerPaid_and_not_quotientUnique

end CollatzConjecture.CGSevenRowOwnerPaidIffRegime
