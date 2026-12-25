import Collatz.Community.Ledger.CGSevenRowSixRegimeSignatureRecovery
import Collatz.Community.Ledger.CGSevenRowSixRegimeObservableRecovery

/-! Cheaper signature recovery for the six
regimes of the conditional discount test (notes
n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowSixRegimeSignatureRecovery` and
`CGSevenRowSixRegimeObservableRecovery`.  On a
seven-row helper each of the six regimes is
recovered from its signature: location (collapsed
or residual), strict price advantage status,
unpaid-row status, and quotient uniqueness
status.  The six signatures are distinct and cover
every possibility; the remaining signature
combinations are impossible, grouped as: collapsed
with an unpaid-row witness; no strict price
advantage with an unpaid-row witness; no strict
price advantage without quotient uniqueness; and
strict price advantage with quotient uniqueness
but no unpaid-row witness.  Whether quotient
uniqueness holds, whether an unpaid-row or alien
witness is satisfiable, the necessity projection
over all 71 forms, and the unconditional full two
iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeCheaperSignatureRecovery
open Row314BatchPointed (weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualQuotientRegime ResidualAlienRegime)
open CGSevenRowSixRegimeSplit
  (ResidualUnpaidQuotientRegime
   ResidualUnpaidAlienRegime)

/-- CollapsedQuotientRegime cheaper signature. -/
theorem collapsedQuotientRegime_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.collapsedQuotientRegime_signature_iff
        hit).1 h
    have hcheap :
        ¬ weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).2 (Or.inl h)
    exact ⟨hs.1, hcheap, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.collapsedQuotientRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩

/-- CollapsedAlienRegime cheaper signature. -/
theorem collapsedAlienRegime_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.collapsedAlienRegime_signature_iff
        hit).1 h
    have hcheap :
        weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
        hit).2 (Or.inl h)
    exact ⟨hs.1, hcheap, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.collapsedAlienRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩

/-- ResidualUnpaidQuotientRegime cheaper signature. -/
theorem residualUnpaidQuotientRegime_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidQuotientRegime c w ↔
      ResidualRow c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.residualUnpaidQuotientRegime_signature_iff
        hit).1 h
    have hcheap :
        weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
        hit).2 (Or.inr (Or.inl h))
    exact ⟨hs.1, hcheap, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.residualUnpaidQuotientRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩

/-- ResidualUnpaidAlienRegime cheaper signature. -/
theorem residualUnpaidAlienRegime_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidAlienRegime c w ↔
      ResidualRow c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.residualUnpaidAlienRegime_signature_iff
        hit).1 h
    have hcheap :
        weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inl h)))
    exact ⟨hs.1, hcheap, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.residualUnpaidAlienRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩

/-- ResidualQuotientRegime cheaper signature. -/
theorem residualQuotientRegime_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.residualQuotientRegime_signature_iff
        hit).1 h
    have hcheap :
        ¬ weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).2 (Or.inr h)
    exact ⟨hs.1, hcheap, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.residualQuotientRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩

/-- ResidualAlienRegime cheaper signature. -/
theorem residualAlienRegime_cheaper_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.residualAlienRegime_signature_iff
        hit).1 h
    have hcheap :
        weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inr h)))
    exact ⟨hs.1, hcheap, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.residualAlienRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩

/-- Collapsed location with an unpaid-row witness
is impossible, at either cheaper and quotient
status. -/
theorem collapsed_unpaid_cheaper_signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧
        CGWitnessSufficiency.UnpaidRow c w) :=
  CGSevenRowSixRegimeSignatureRecovery.collapsed_and_unpaidRow_impossible
    hit

/-- No strict price advantage with an unpaid-row
witness is impossible. -/
theorem not_cheaper_unpaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  rintro ⟨hcheap, hunpaid⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).1 hcheap with h | h
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.collapsedQuotientRegime_signature_iff
        hit).1 h).2.1 hunpaid
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.residualQuotientRegime_signature_iff
        hit).1 h).2.1 hunpaid

/-- No strict price advantage without quotient
uniqueness is impossible. -/
theorem not_cheaper_not_quotient_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ QuotientUnique c) := by
  rintro ⟨hcheap, hquot⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).1 hcheap with h | h
  · exact hquot
      ((CGSevenRowSixRegimeSignatureRecovery.collapsedQuotientRegime_signature_iff
        hit).1 h).2.2
  · exact hquot
      ((CGSevenRowSixRegimeSignatureRecovery.residualQuotientRegime_signature_iff
        hit).1 h).2.2

/-- Strict price advantage with quotient
uniqueness but no unpaid-row witness is
impossible. -/
theorem cheaper_quotient_not_unpaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (weight c < weight (CGRowArithmetic.buyer w) ∧
        QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  rintro ⟨hcheap, hquot, hunpaid⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
        hit).1 hcheap with h | h | h | h
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.collapsedAlienRegime_signature_iff
        hit).1 h).2.2 hquot
  · exact hunpaid
      ((CGSevenRowSixRegimeSignatureRecovery.residualUnpaidQuotientRegime_signature_iff
        hit).1 h).2.1
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.residualUnpaidAlienRegime_signature_iff
        hit).1 h).2.2 hquot
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.residualAlienRegime_signature_iff
        hit).1 h).2.2 hquot

/-- The six cheaper signatures cover every
seven-row helper. -/
theorem cheaper_signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧
      ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      QuotientUnique c) ∨
    (CollapsedClass c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      CGWitnessSufficiency.UnpaidRow c w ∧
      QuotientUnique c) ∨
    (ResidualRow c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧
      ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      QuotientUnique c) ∨
    (ResidualRow c w ∧
      weight c < weight (CGRowArithmetic.buyer w) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ QuotientUnique c) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_cheaper_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_cheaper_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_cheaper_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_cheaper_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_cheaper_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_cheaper_signature_iff
        hit).1 h.1)))))

#print axioms collapsedQuotientRegime_cheaper_signature_iff
#print axioms collapsedAlienRegime_cheaper_signature_iff
#print axioms residualUnpaidQuotientRegime_cheaper_signature_iff
#print axioms residualUnpaidAlienRegime_cheaper_signature_iff
#print axioms residualQuotientRegime_cheaper_signature_iff
#print axioms residualAlienRegime_cheaper_signature_iff
#print axioms collapsed_unpaid_cheaper_signature_impossible
#print axioms not_cheaper_unpaid_impossible
#print axioms not_cheaper_not_quotient_impossible
#print axioms cheaper_quotient_not_unpaid_impossible
#print axioms cheaper_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeCheaperSignatureRecovery
