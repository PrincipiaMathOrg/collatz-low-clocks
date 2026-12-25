import Collatz.Community.Ledger.CGSevenRowSixRegimeSignatureRecovery

/-! Owner-Paid signature recovery for the six
regimes of the conditional discount test (notes
n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowSixRegimeSignatureRecovery`.  On a
seven-row helper each of the six regimes is
recovered from its signature: location (collapsed
or residual), row-owner Paid status, and quotient
uniqueness status.  The six signatures are
distinct, they cover every possibility, and the
two remaining signature combinations are
impossible: a collapsed helper always has row-owner
Paid.  Whether quotient uniqueness holds, whether
an unpaid-row or alien witness is satisfiable, the
necessity projection over all 71 forms, and the
unconditional full two iff statements remain
open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeOwnerPaidSignatureRecovery
open CGWitnessQuotientUnique (QuotientUnique)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualQuotientRegime ResidualAlienRegime)
open CGSevenRowSixRegimeSplit
  (ResidualUnpaidQuotientRegime
   ResidualUnpaidAlienRegime)

private theorem signature_collapsedQuotient
    {c w : ℕ} (h : CollapsedQuotientRegime c w) :
    CollapsedClass c w ∧
      RowOwnerPaid c w ∧
      QuotientUnique c :=
  ⟨h.1, h.2.1, h.2.2.2⟩

private theorem signature_collapsedAlien
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (h : CollapsedAlienRegime c w) :
    CollapsedClass c w ∧
      RowOwnerPaid c w ∧
      ¬ QuotientUnique c :=
  ⟨h.1, h.2.1,
    fun hquot =>
      (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
        hit).1 hquot h.2.2.2⟩

private theorem signature_residualUnpaidQuotient
    {c w : ℕ} (h : ResidualUnpaidQuotientRegime c w) :
    ResidualRow c w ∧
      ¬ RowOwnerPaid c w ∧
      QuotientUnique c :=
  ⟨h.1.1, h.1.2.1, h.2⟩

private theorem signature_residualUnpaidAlien
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (h : ResidualUnpaidAlienRegime c w) :
    ResidualRow c w ∧
      ¬ RowOwnerPaid c w ∧
      ¬ QuotientUnique c :=
  ⟨h.1.1, h.1.2.1,
    fun hquot =>
      (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
        hit).1 hquot h.2⟩

private theorem signature_residualQuotient
    {c w : ℕ} (h : ResidualQuotientRegime c w) :
    ResidualRow c w ∧
      RowOwnerPaid c w ∧
      QuotientUnique c :=
  ⟨h.1, h.2.1, h.2.2.1⟩

private theorem signature_residualAlien
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (h : ResidualAlienRegime c w) :
    ResidualRow c w ∧
      RowOwnerPaid c w ∧
      ¬ QuotientUnique c :=
  ⟨h.1, h.2.1,
    fun hquot =>
      (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
        hit).1 hquot h.2.2.1⟩

/-- CollapsedQuotientRegime owner-Paid signature. -/
theorem collapsedQuotientRegime_ownerPaid_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧
        RowOwnerPaid c w ∧
        QuotientUnique c := by
  constructor
  · exact signature_collapsedQuotient
  · rintro ⟨h1, h2, h3⟩
    rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
        hit with h | h | h | h | h | h
    · exact h.1
    · exact absurd h3 (signature_collapsedAlien hit h.1).2.2
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h1 (signature_residualUnpaidQuotient h.1).1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h1 (signature_residualUnpaidAlien hit h.1).1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h1 (signature_residualQuotient h.1).1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h1 (signature_residualAlien hit h.1).1).elim

/-- CollapsedAlienRegime owner-Paid signature. -/
theorem collapsedAlienRegime_ownerPaid_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧
        RowOwnerPaid c w ∧
        ¬ QuotientUnique c := by
  constructor
  · exact signature_collapsedAlien hit
  · rintro ⟨h1, h2, h3⟩
    rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
        hit with h | h | h | h | h | h
    · exact absurd (signature_collapsedQuotient h.1).2.2 h3
    · exact h.1
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h1 (signature_residualUnpaidQuotient h.1).1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h1 (signature_residualUnpaidAlien hit h.1).1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h1 (signature_residualQuotient h.1).1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h1 (signature_residualAlien hit h.1).1).elim

/-- ResidualUnpaidQuotientRegime owner-Paid signature. -/
theorem residualUnpaidQuotientRegime_ownerPaid_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidQuotientRegime c w ↔
      ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        QuotientUnique c := by
  constructor
  · exact signature_residualUnpaidQuotient
  · rintro ⟨h1, h2, h3⟩
    rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
        hit with h | h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        (signature_collapsedQuotient h.1).1 h1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        (signature_collapsedAlien hit h.1).1 h1).elim
    · exact h.1
    · exact absurd h3 (signature_residualUnpaidAlien hit h.1).2.2
    · exact absurd (signature_residualQuotient h.1).2.1 h2
    · exact absurd (signature_residualAlien hit h.1).2.1 h2

/-- ResidualUnpaidAlienRegime owner-Paid signature. -/
theorem residualUnpaidAlienRegime_ownerPaid_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidAlienRegime c w ↔
      ResidualRow c w ∧
        ¬ RowOwnerPaid c w ∧
        ¬ QuotientUnique c := by
  constructor
  · exact signature_residualUnpaidAlien hit
  · rintro ⟨h1, h2, h3⟩
    rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
        hit with h | h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        (signature_collapsedQuotient h.1).1 h1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        (signature_collapsedAlien hit h.1).1 h1).elim
    · exact absurd (signature_residualUnpaidQuotient h.1).2.2 h3
    · exact h.1
    · exact absurd (signature_residualQuotient h.1).2.1 h2
    · exact absurd (signature_residualAlien hit h.1).2.1 h2

/-- ResidualQuotientRegime owner-Paid signature. -/
theorem residualQuotientRegime_ownerPaid_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧
        RowOwnerPaid c w ∧
        QuotientUnique c := by
  constructor
  · exact signature_residualQuotient
  · rintro ⟨h1, h2, h3⟩
    rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
        hit with h | h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        (signature_collapsedQuotient h.1).1 h1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        (signature_collapsedAlien hit h.1).1 h1).elim
    · exact absurd h2 (signature_residualUnpaidQuotient h.1).2.1
    · exact absurd h2 (signature_residualUnpaidAlien hit h.1).2.1
    · exact h.1
    · exact absurd h3 (signature_residualAlien hit h.1).2.2

/-- ResidualAlienRegime owner-Paid signature. -/
theorem residualAlienRegime_ownerPaid_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧
        RowOwnerPaid c w ∧
        ¬ QuotientUnique c := by
  constructor
  · exact signature_residualAlien hit
  · rintro ⟨h1, h2, h3⟩
    rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
        hit with h | h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        (signature_collapsedQuotient h.1).1 h1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        (signature_collapsedAlien hit h.1).1 h1).elim
    · exact absurd h2 (signature_residualUnpaidQuotient h.1).2.1
    · exact absurd h2 (signature_residualUnpaidAlien hit h.1).2.1
    · exact absurd (signature_residualQuotient h.1).2.2 h3
    · exact h.1

/-- Collapsed location together with failure of
row-owner Paid is impossible on a seven-row
helper, at either quotient uniqueness status. -/
theorem collapsed_and_not_rowOwnerPaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧
        ¬ RowOwnerPaid c w) := by
  rintro ⟨hcoll, hnotpaid⟩
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact hnotpaid (signature_collapsedQuotient h.1).2.1
  · exact hnotpaid (signature_collapsedAlien hit h.1).2.1
  · exact CGResidualRowPartition.not_collapsed_and_residual
      hcoll (signature_residualUnpaidQuotient h.1).1
  · exact CGResidualRowPartition.not_collapsed_and_residual
      hcoll (signature_residualUnpaidAlien hit h.1).1
  · exact CGResidualRowPartition.not_collapsed_and_residual
      hcoll (signature_residualQuotient h.1).1
  · exact CGResidualRowPartition.not_collapsed_and_residual
      hcoll (signature_residualAlien hit h.1).1

/-- The six owner-Paid signatures cover every
seven-row helper. -/
theorem ownerPaid_signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧
      RowOwnerPaid c w ∧
      QuotientUnique c) ∨
    (CollapsedClass c w ∧
      RowOwnerPaid c w ∧
      ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧
      ¬ RowOwnerPaid c w ∧
      QuotientUnique c) ∨
    (ResidualRow c w ∧
      ¬ RowOwnerPaid c w ∧
      ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧
      RowOwnerPaid c w ∧
      QuotientUnique c) ∨
    (ResidualRow c w ∧
      RowOwnerPaid c w ∧
      ¬ QuotientUnique c) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl (signature_collapsedQuotient h.1)
  · exact Or.inr (Or.inl (signature_collapsedAlien hit h.1))
  · exact Or.inr (Or.inr (Or.inl (signature_residualUnpaidQuotient h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (signature_residualUnpaidAlien hit h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (signature_residualQuotient h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((signature_residualAlien hit h.1))))))

#print axioms collapsedQuotientRegime_ownerPaid_signature_iff
#print axioms collapsedAlienRegime_ownerPaid_signature_iff
#print axioms residualUnpaidQuotientRegime_ownerPaid_signature_iff
#print axioms residualUnpaidAlienRegime_ownerPaid_signature_iff
#print axioms residualQuotientRegime_ownerPaid_signature_iff
#print axioms residualAlienRegime_ownerPaid_signature_iff
#print axioms collapsed_and_not_rowOwnerPaid_impossible
#print axioms ownerPaid_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeOwnerPaidSignatureRecovery
