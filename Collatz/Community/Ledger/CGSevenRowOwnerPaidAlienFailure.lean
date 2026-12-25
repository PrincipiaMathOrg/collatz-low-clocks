import Collatz.Community.Ledger.CGSevenRowOwnerPaidIffRegime

/-! Owner-Paid alien form of iff failure for the conditional
discount test (notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowOwnerPaidIffRegime`.  Failure of either single iff
statement, equivalently of the pair, was already characterized
as an alien witness owner with no unpaid-row witness, and as
row-owner Paid with failure of quotient uniqueness.  Joining the
two: that failure is exactly an alien witness owner together
with the matching row owner Paid at the original stock, so
proving the row owner Paid can never by itself repair the iff
statements while an alien owner exists; conversely each single
iff, and the pair, holds exactly when there is no alien owner
or the row owner is not Paid.  Whether quotient uniqueness
holds, whether an unpaid-row or alien witness is satisfiable,
the necessity projection over all 71 forms, and the
unconditional full two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowOwnerPaidAlienFailure
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGAlienWitnessOwner (AlienWitnessOwner)

/-- Failure of the Discounted single iff is exactly an alien
witness owner with the matching row owner Paid. -/
theorem discounted_failure_iff_alien_and_rowOwnerPaid
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ↔
      (∃ h, AlienWitnessOwner h c w) ∧ RowOwnerPaid c w := by
  rw [CGAlienWitnessCharacterization.failure_iff_alienWitnessOwner_and_not_unpaidRow
    hit, ← CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow]

/-- Failure of the cheaper single iff is exactly an alien
witness owner with the matching row owner Paid. -/
theorem cheaper_failure_iff_alien_and_rowOwnerPaid
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      (∃ h, AlienWitnessOwner h c w) ∧ RowOwnerPaid c w := by
  rw [CGAlienWitnessCharacterization.cheaper_failure_iff_alienWitnessOwner_and_not_unpaidRow
    hit, ← CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow]

/-- Failure of the pair of single iff statements is exactly an
alien witness owner with the matching row owner Paid. -/
theorem not_two_iff_iff_alien_and_rowOwnerPaid
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
      (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      (∃ h, AlienWitnessOwner h c w) ∧ RowOwnerPaid c w := by
  rw [CGSevenRowTwoIffAlien.not_two_iff_iff_alienWitnessOwner_and_not_unpaidRow
    hit, ← CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow]

/-- Row-owner Paid with failure of quotient uniqueness is
exactly an alien witness owner with the matching row owner
Paid. -/
theorem rowOwnerPaid_and_not_quotientUnique_iff_alien_and_rowOwnerPaid
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    RowOwnerPaid c w ∧ ¬ QuotientUnique c ↔
      (∃ h, AlienWitnessOwner h c w) ∧ RowOwnerPaid c w := by
  rw [← CGAlienWitnessUniqueIff.exists_alienWitnessOwner_iff_not_quotientUnique
    hit, and_comm]

/-- The Discounted single iff holds exactly when there is no
alien owner or the row owner is not Paid. -/
theorem discounted_single_iff_iff_not_alien_or_not_rowOwnerPaid
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ↔
      (¬ ∃ h, AlienWitnessOwner h c w) ∨ ¬ RowOwnerPaid c w := by
  rw [← not_not (a := Discounted c ↔
      CGWitnessSufficiency.UnpaidRow c w),
    discounted_failure_iff_alien_and_rowOwnerPaid hit, not_and_or]

/-- The cheaper single iff holds exactly when there is no
alien owner or the row owner is not Paid. -/
theorem cheaper_single_iff_iff_not_alien_or_not_rowOwnerPaid
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      (¬ ∃ h, AlienWitnessOwner h c w) ∨ ¬ RowOwnerPaid c w := by
  rw [← not_not (a := weight c < weight (CGRowArithmetic.buyer w) ↔
      CGWitnessSufficiency.UnpaidRow c w),
    cheaper_failure_iff_alien_and_rowOwnerPaid hit, not_and_or]

/-- Both single iff statements together hold exactly when
there is no alien owner or the row owner is not Paid. -/
theorem two_iff_iff_not_alien_or_not_rowOwnerPaid
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
      (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      (¬ ∃ h, AlienWitnessOwner h c w) ∨ ¬ RowOwnerPaid c w := by
  rw [← not_not (a := (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
      (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w)),
    not_two_iff_iff_alien_and_rowOwnerPaid hit, not_and_or]

#print axioms discounted_failure_iff_alien_and_rowOwnerPaid
#print axioms cheaper_failure_iff_alien_and_rowOwnerPaid
#print axioms not_two_iff_iff_alien_and_rowOwnerPaid
#print axioms rowOwnerPaid_and_not_quotientUnique_iff_alien_and_rowOwnerPaid
#print axioms discounted_single_iff_iff_not_alien_or_not_rowOwnerPaid
#print axioms cheaper_single_iff_iff_not_alien_or_not_rowOwnerPaid
#print axioms two_iff_iff_not_alien_or_not_rowOwnerPaid

end CollatzConjecture.CGSevenRowOwnerPaidAlienFailure
