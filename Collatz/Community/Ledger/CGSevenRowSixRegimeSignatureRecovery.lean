import Collatz.Community.Ledger.CGSevenRowSixRegimeObservableRecovery

/-! Signature recovery for the six regimes of the
conditional discount test (notes n-2d3dd0019b,
n-43c0fecfba), continuing
`CGSevenRowSixRegimeObservableRecovery`.  On a
seven-row helper each of the six regimes is
recovered from its signature: location (collapsed
or residual), unpaid-row status, and quotient
uniqueness status.  The six signatures are
distinct, they cover every possibility, and the
two remaining signature combinations are
impossible: a collapsed helper never has an
unpaid-row witness.  Whether quotient uniqueness
holds, whether an unpaid-row or alien witness is
satisfiable, the necessity projection over all 71
forms, and the unconditional full two iff
statements remain open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeSignatureRecovery
open CGWitnessQuotientUnique (QuotientUnique)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualQuotientRegime ResidualAlienRegime)
open CGSevenRowSixRegimeSplit
  (ResidualUnpaidQuotientRegime
   ResidualUnpaidAlienRegime)

private theorem signature_collapsedQuotient
    {c w : ℕ} (h : CollapsedQuotientRegime c w) :
    CollapsedClass c w ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      QuotientUnique c :=
  ⟨h.1,
    fun hunpaid =>
      (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        h.2.1) hunpaid,
    h.2.2.2⟩

private theorem signature_collapsedAlien
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (h : CollapsedAlienRegime c w) :
    CollapsedClass c w ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ QuotientUnique c :=
  ⟨h.1,
    fun hunpaid =>
      (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        h.2.1) hunpaid,
    fun hquot =>
      (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
        hit).1 hquot h.2.2.2⟩

private theorem signature_residualUnpaidQuotient
    {c w : ℕ} (h : ResidualUnpaidQuotientRegime c w) :
    ResidualRow c w ∧
      CGWitnessSufficiency.UnpaidRow c w ∧
      QuotientUnique c :=
  ⟨h.1.1, h.1.2.2.1, h.2⟩

private theorem signature_residualUnpaidAlien
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (h : ResidualUnpaidAlienRegime c w) :
    ResidualRow c w ∧
      CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ QuotientUnique c :=
  ⟨h.1.1, h.1.2.2.1,
    fun hquot =>
      (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
        hit).1 hquot h.2⟩

private theorem signature_residualQuotient
    {c w : ℕ} (h : ResidualQuotientRegime c w) :
    ResidualRow c w ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      QuotientUnique c :=
  ⟨h.1,
    fun hunpaid =>
      (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        h.2.1) hunpaid,
    h.2.2.1⟩

private theorem signature_residualAlien
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (h : ResidualAlienRegime c w) :
    ResidualRow c w ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ QuotientUnique c :=
  ⟨h.1,
    fun hunpaid =>
      (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        h.2.1) hunpaid,
    fun hquot =>
      (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
        hit).1 hquot h.2.2.1⟩

/-- Collapsed quotient signature: collapsed, no
unpaid-row witness, quotient uniqueness. -/
theorem collapsedQuotientRegime_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c := by
  constructor
  · exact signature_collapsedQuotient
  · rintro ⟨hcoll, -, hquot⟩
    rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
        hit with h | h | h | h | h | h
    · exact h.1
    · exact absurd hquot
        (signature_collapsedAlien hit h.1).2.2
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll (signature_residualUnpaidQuotient h.1).1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll (signature_residualUnpaidAlien hit h.1).1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll (signature_residualQuotient h.1).1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll (signature_residualAlien hit h.1).1).elim

/-- Collapsed alien signature: collapsed, no
unpaid-row witness, no quotient uniqueness. -/
theorem collapsedAlienRegime_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c := by
  constructor
  · exact signature_collapsedAlien hit
  · rintro ⟨hcoll, -, hnotquot⟩
    rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
        hit with h | h | h | h | h | h
    · exact absurd (signature_collapsedQuotient h.1).2.2
        hnotquot
    · exact h.1
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll (signature_residualUnpaidQuotient h.1).1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll (signature_residualUnpaidAlien hit h.1).1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll (signature_residualQuotient h.1).1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll (signature_residualAlien hit h.1).1).elim

/-- Residual unpaid quotient signature: residual,
unpaid-row witness, quotient uniqueness. -/
theorem residualUnpaidQuotientRegime_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidQuotientRegime c w ↔
      ResidualRow c w ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c := by
  constructor
  · exact signature_residualUnpaidQuotient
  · rintro ⟨hres, hunpaid, hquot⟩
    rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
        hit with h | h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        (signature_collapsedQuotient h.1).1 hres).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        (signature_collapsedAlien hit h.1).1 hres).elim
    · exact h.1
    · exact absurd hquot
        (signature_residualUnpaidAlien hit h.1).2.2
    · exact absurd hunpaid
        (signature_residualQuotient h.1).2.1
    · exact absurd hunpaid
        (signature_residualAlien hit h.1).2.1

/-- Residual unpaid alien signature: residual,
unpaid-row witness, no quotient uniqueness. -/
theorem residualUnpaidAlienRegime_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidAlienRegime c w ↔
      ResidualRow c w ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c := by
  constructor
  · exact signature_residualUnpaidAlien hit
  · rintro ⟨hres, hunpaid, hnotquot⟩
    rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
        hit with h | h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        (signature_collapsedQuotient h.1).1 hres).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        (signature_collapsedAlien hit h.1).1 hres).elim
    · exact absurd
        (signature_residualUnpaidQuotient h.1).2.2 hnotquot
    · exact h.1
    · exact absurd hunpaid
        (signature_residualQuotient h.1).2.1
    · exact absurd hunpaid
        (signature_residualAlien hit h.1).2.1

/-- Residual quotient signature: residual, no
unpaid-row witness, quotient uniqueness. -/
theorem residualQuotientRegime_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c := by
  constructor
  · exact signature_residualQuotient
  · rintro ⟨hres, hnotunpaid, hquot⟩
    rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
        hit with h | h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        (signature_collapsedQuotient h.1).1 hres).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        (signature_collapsedAlien hit h.1).1 hres).elim
    · exact absurd
        (signature_residualUnpaidQuotient h.1).2.1 hnotunpaid
    · exact absurd
        (signature_residualUnpaidAlien hit h.1).2.1 hnotunpaid
    · exact h.1
    · exact absurd hquot
        (signature_residualAlien hit h.1).2.2

/-- Residual alien signature: residual, no
unpaid-row witness, no quotient uniqueness. -/
theorem residualAlienRegime_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c := by
  constructor
  · exact signature_residualAlien hit
  · rintro ⟨hres, hnotunpaid, hnotquot⟩
    rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
        hit with h | h | h | h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        (signature_collapsedQuotient h.1).1 hres).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        (signature_collapsedAlien hit h.1).1 hres).elim
    · exact absurd
        (signature_residualUnpaidQuotient h.1).2.1 hnotunpaid
    · exact absurd
        (signature_residualUnpaidAlien hit h.1).2.1 hnotunpaid
    · exact absurd (signature_residualQuotient h.1).2.2
        hnotquot
    · exact h.1

/-- Collapsed location together with an unpaid-row
witness is impossible on a seven-row helper, at
either quotient uniqueness status. -/
theorem collapsed_and_unpaidRow_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  rintro ⟨hcoll, hunpaid⟩
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact (signature_collapsedQuotient h.1).2.1 hunpaid
  · exact (signature_collapsedAlien hit h.1).2.1 hunpaid
  · exact CGResidualRowPartition.not_collapsed_and_residual
      hcoll (signature_residualUnpaidQuotient h.1).1
  · exact CGResidualRowPartition.not_collapsed_and_residual
      hcoll (signature_residualUnpaidAlien hit h.1).1
  · exact CGResidualRowPartition.not_collapsed_and_residual
      hcoll (signature_residualQuotient h.1).1
  · exact CGResidualRowPartition.not_collapsed_and_residual
      hcoll (signature_residualAlien hit h.1).1

/-- The six signatures cover every seven-row
helper: one of the six signature conjunctions
always holds. -/
theorem signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      QuotientUnique c) ∨
    (CollapsedClass c w ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧
      CGWitnessSufficiency.UnpaidRow c w ∧
      QuotientUnique c) ∨
    (ResidualRow c w ∧
      CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      QuotientUnique c) ∨
    (ResidualRow c w ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ QuotientUnique c) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl (signature_collapsedQuotient h.1)
  · exact Or.inr (Or.inl
      (signature_collapsedAlien hit h.1))
  · exact Or.inr (Or.inr (Or.inl
      (signature_residualUnpaidQuotient h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (signature_residualUnpaidAlien hit h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (signature_residualQuotient h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (signature_residualAlien hit h.1)))))

#print axioms collapsedQuotientRegime_signature_iff
#print axioms collapsedAlienRegime_signature_iff
#print axioms residualUnpaidQuotientRegime_signature_iff
#print axioms residualUnpaidAlienRegime_signature_iff
#print axioms residualQuotientRegime_signature_iff
#print axioms residualAlienRegime_signature_iff
#print axioms collapsed_and_unpaidRow_impossible
#print axioms signature_cover

end CollatzConjecture.CGSevenRowSixRegimeSignatureRecovery
