import Collatz.Community.Ledger.CGSevenRowFiveRegimeQuotientRecovery

/-! Pair recovery for the five named regimes of the
conditional discount test (notes n-2d3dd0019b,
n-43c0fecfba), continuing
`CGSevenRowFiveRegimeQuotientRecovery`.  On a
seven-row helper, location together with an alien
witness (or its absence), residual location with
quotient status and a discount, and row-owner Paid
status together with alien/quotient/discount data
recover the corresponding named regimes; collapsed
location excludes an unpaid-row witness.  Whether
quotient uniqueness holds, whether an unpaid-row
or alien witness is satisfiable, the necessity
projection over all 71 forms, and the unconditional
full two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowFiveRegimePairRecovery
open Row314BatchPointed (Discounted)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualUnpaidRegime ResidualQuotientRegime
   ResidualAlienRegime)

/-- Collapsed location with an alien witness owner
is exactly the collapsed alien regime. -/
theorem collapsed_and_alien_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧
        (∃ h, AlienWitnessOwner h c w)) ↔
      CollapsedAlienRegime c w := by
  constructor
  · rintro ⟨hcoll, halien⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact absurd halien
        ((CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
          hit).1 h.1.2.2.2)
    · exact h.1
    · exact (CGResidualRowPartition.not_collapsed_and_residual hcoll h.1.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual hcoll h.1.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual hcoll h.1.1).elim
  · intro h
    exact ⟨h.1, h.2.2.2⟩

/-- Collapsed location with no alien witness owner
is exactly the collapsed quotient regime. -/
theorem collapsed_and_not_alien_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧
        ¬ ∃ h, AlienWitnessOwner h c w) ↔
      CollapsedQuotientRegime c w := by
  constructor
  · rintro ⟨hcoll, hnotalien⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact h.1
    · exact absurd h.1.2.2.2 hnotalien
    · exact (CGResidualRowPartition.not_collapsed_and_residual hcoll h.1.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual hcoll h.1.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual hcoll h.1.1).elim
  · intro h
    exact ⟨h.1,
      (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
        hit).1 h.2.2.2⟩

/-- Residual location with an alien witness owner
and no unpaid-row witness is exactly the residual
alien regime. -/
theorem residual_and_alien_and_not_unpaidRow_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (ResidualRow c w ∧
        (∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) ↔
      ResidualAlienRegime c w := by
  constructor
  · rintro ⟨hres, halien, hnotunpaid⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual h.1.1 hres).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual h.1.1 hres).elim
    · exact absurd h.1.2.2.1 hnotunpaid
    · exact absurd halien
        ((CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
          hit).1 h.1.2.2.1)
    · exact h.1
  · intro h
    exact ⟨h.1, h.2.2.1,
      CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        h.2.1⟩

/-- Residual location with quotient uniqueness and
a discount is exactly the residual unpaid regime
with quotient uniqueness. -/
theorem residual_and_quotientUnique_and_discounted_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (ResidualRow c w ∧ QuotientUnique c ∧
        Discounted c) ↔
      ResidualUnpaidRegime c w ∧ QuotientUnique c := by
  constructor
  · rintro ⟨hres, hquot, hdisc⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual h.1.1 hres).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual h.1.1 hres).elim
    · exact ⟨h.1, hquot⟩
    · exact absurd hdisc h.1.2.2.2
    · exact absurd hquot
        (fun hq =>
          (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
            hit).1 hq h.1.2.2.1)
  · rintro ⟨h, hquot⟩
    exact ⟨h.1, hquot, h.2.2.2⟩

/-- Residual location without quotient uniqueness
and with a discount is exactly the residual alien
regime, or the residual unpaid regime without
quotient uniqueness. -/
theorem residual_and_not_quotientUnique_and_discounted_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (ResidualRow c w ∧ ¬ QuotientUnique c ∧
        Discounted c) ↔
      ResidualAlienRegime c w ∨
        (ResidualUnpaidRegime c w ∧
          ¬ QuotientUnique c) := by
  constructor
  · rintro ⟨hres, hnotquot, _hdisc⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual h.1.1 hres).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual h.1.1 hres).elim
    · exact Or.inr ⟨h.1, hnotquot⟩
    · exact absurd h.1.2.2.1 hnotquot
    · exact Or.inl h.1
  · rintro (h | h)
    · refine ⟨h.1, ?_, h.2.2.2⟩
      exact fun hquot =>
        (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
          hit).1 hquot h.2.2.1
    · exact ⟨h.1.1, h.2, h.1.2.2.2⟩

/-- Collapsed location excludes an unpaid-row
witness on a seven-row helper. -/
theorem not_collapsed_and_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧
      CGWitnessSufficiency.UnpaidRow c w) := by
  rintro ⟨hcoll, hunpaid⟩
  rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
      hit with h | h | h | h | h
  · exact CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
      h.1.2.1 hunpaid
  · exact CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
      h.1.2.1 hunpaid
  · exact CGResidualRowPartition.not_collapsed_and_residual hcoll h.1.1
  · exact CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
      h.1.2.1 hunpaid
  · exact CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
      h.1.2.1 hunpaid

/-- Residual location with an unpaid-row witness is
exactly the residual unpaid regime. -/
theorem residual_and_unpaidRow_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (ResidualRow c w ∧
        CGWitnessSufficiency.UnpaidRow c w) ↔
      ResidualUnpaidRegime c w := by
  constructor
  · rintro ⟨hres, hunpaid⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual h.1.1 hres).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual h.1.1 hres).elim
    · exact h.1
    · exact absurd hunpaid
        (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
          h.1.2.1)
    · exact absurd hunpaid
        (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
          h.1.2.1)
  · intro h
    exact ⟨h.1, h.2.2.1⟩

/-- Row-owner Paid with an alien witness owner is
exactly an alien regime. -/
theorem rowOwnerPaid_and_alien_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (RowOwnerPaid c w ∧
        (∃ h, AlienWitnessOwner h c w)) ↔
      CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w := by
  constructor
  · rintro ⟨hpaid, halien⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact absurd halien
        ((CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
          hit).1 h.1.2.2.2)
    · exact Or.inl h.1
    · exact absurd hpaid h.1.2.1
    · exact absurd halien
        ((CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
          hit).1 h.1.2.2.1)
    · exact Or.inr h.1
  · rintro (h | h)
    · exact ⟨h.2.1, h.2.2.2⟩
    · exact ⟨h.2.1, h.2.2.1⟩

/-- Row-owner Paid with quotient uniqueness is
exactly a quotient regime. -/
theorem rowOwnerPaid_and_quotientUnique_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (RowOwnerPaid c w ∧ QuotientUnique c) ↔
      CollapsedQuotientRegime c w ∨
        ResidualQuotientRegime c w := by
  constructor
  · rintro ⟨hpaid, hquot⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact Or.inl h.1
    · exact absurd hquot
        (fun hq =>
          (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
            hit).1 hq h.1.2.2.2)
    · exact absurd hpaid h.1.2.1
    · exact Or.inr h.1
    · exact absurd hquot
        (fun hq =>
          (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
            hit).1 hq h.1.2.2.1)
  · rintro (h | h)
    · exact ⟨h.2.1, h.2.2.2⟩
    · exact ⟨h.2.1, h.2.2.1⟩

/-- Failure of row-owner Paid with quotient
uniqueness is exactly the residual unpaid regime
with quotient uniqueness. -/
theorem not_rowOwnerPaid_and_quotientUnique_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ RowOwnerPaid c w ∧ QuotientUnique c) ↔
      ResidualUnpaidRegime c w ∧ QuotientUnique c := by
  constructor
  · rintro ⟨hnotpaid, hquot⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact absurd h.1.2.1 hnotpaid
    · exact absurd h.1.2.1 hnotpaid
    · exact ⟨h.1, hquot⟩
    · exact absurd h.1.2.1 hnotpaid
    · exact absurd h.1.2.1 hnotpaid
  · rintro ⟨h, hquot⟩
    exact ⟨h.2.1, hquot⟩

/-- Failure of row-owner Paid with an alien witness
owner is exactly the residual unpaid regime with an
alien witness owner. -/
theorem not_rowOwnerPaid_and_alien_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ RowOwnerPaid c w ∧
        (∃ h, AlienWitnessOwner h c w)) ↔
      ResidualUnpaidRegime c w ∧
        (∃ h, AlienWitnessOwner h c w) := by
  constructor
  · rintro ⟨hnotpaid, halien⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact absurd h.1.2.1 hnotpaid
    · exact absurd h.1.2.1 hnotpaid
    · exact ⟨h.1, halien⟩
    · exact absurd h.1.2.1 hnotpaid
    · exact absurd h.1.2.1 hnotpaid
  · rintro ⟨h, halien⟩
    exact ⟨h.2.1, halien⟩

/-- A discount with row-owner Paid is exactly an
alien regime. -/
theorem discounted_and_rowOwnerPaid_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ∧ RowOwnerPaid c w) ↔
      CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w := by
  constructor
  · rintro ⟨hdisc, hpaid⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact absurd hdisc h.1.2.2.1
    · exact Or.inl h.1
    · exact absurd hpaid h.1.2.1
    · exact absurd hdisc h.1.2.2.2
    · exact Or.inr h.1
  · rintro (h | h)
    · exact ⟨h.2.2.1, h.2.1⟩
    · exact ⟨h.2.2.2, h.2.1⟩

/-- No discount with row-owner Paid is exactly a
quotient regime. -/
theorem not_discounted_and_rowOwnerPaid_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ Discounted c ∧ RowOwnerPaid c w) ↔
      CollapsedQuotientRegime c w ∨
        ResidualQuotientRegime c w := by
  constructor
  · rintro ⟨hnotdisc, hpaid⟩
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact Or.inl h.1
    · exact absurd h.1.2.2.1 hnotdisc
    · exact absurd hpaid h.1.2.1
    · exact Or.inr h.1
    · exact absurd h.1.2.2.2 hnotdisc
  · rintro (h | h)
    · exact ⟨h.2.2.1, h.2.1⟩
    · exact ⟨h.2.2.2, h.2.1⟩

#print axioms collapsed_and_alien_iff
#print axioms collapsed_and_not_alien_iff
#print axioms residual_and_alien_and_not_unpaidRow_iff
#print axioms residual_and_quotientUnique_and_discounted_iff
#print axioms residual_and_not_quotientUnique_and_discounted_iff
#print axioms not_collapsed_and_unpaidRow
#print axioms residual_and_unpaidRow_iff
#print axioms rowOwnerPaid_and_alien_iff
#print axioms rowOwnerPaid_and_quotientUnique_iff
#print axioms not_rowOwnerPaid_and_quotientUnique_iff
#print axioms not_rowOwnerPaid_and_alien_iff
#print axioms discounted_and_rowOwnerPaid_iff
#print axioms not_discounted_and_rowOwnerPaid_iff

end CollatzConjecture.CGSevenRowFiveRegimePairRecovery
