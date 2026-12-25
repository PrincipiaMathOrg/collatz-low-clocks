import Collatz.Community.Ledger.CGSevenRowSixRegimeSignatureRecovery
import Collatz.Community.Ledger.CGSevenRowSixRegimeObservableRecovery

/-! Cheaper-two-iff signature recovery for the six
regimes of the conditional discount test (notes
n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowSixRegimeSignatureRecovery` and
`CGSevenRowSixRegimeObservableRecovery`.  On a
seven-row helper each of the six regimes is
recovered from its signature: location (collapsed
or residual), strict price advantage status,
status of the two single iff statements together,
unpaid-row status, and quotient uniqueness status.
The six signatures are distinct and cover every
possibility; the remaining signature combinations
are impossible, grouped as: collapsed with an
unpaid-row witness; no strict price advantage
without the two single iff statements, with an
unpaid-row witness, or without quotient
uniqueness; a strict price advantage without the
two single iff statements together with an
unpaid-row witness or with quotient uniqueness;
and a strict price advantage with the two single
iff statements but without an unpaid-row witness.
Whether quotient uniqueness holds, whether an
unpaid-row or alien witness is satisfiable, the
necessity projection over all 71 forms, and the
unconditional full two iff statements remain
open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeCheaperTwoIffSignatureRecovery
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualQuotientRegime ResidualAlienRegime)
open CGSevenRowSixRegimeSplit
  (ResidualUnpaidQuotientRegime
   ResidualUnpaidAlienRegime)


/-- CollapsedQuotientRegime cheaper-two-iff signature. -/
theorem collapsedQuotientRegime_cheaperTwoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
        ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ (CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.collapsedQuotientRegime_signature_iff
        hit).1 h
    have hcheap :
        ¬ (weight c < weight (CGRowArithmetic.buyer w)) :=
      (CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).2 (Or.inl h)
    have htwo :
        ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) :=
      (CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).2 (Or.inl h)
    exact ⟨hs.1, hcheap, htwo, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, -, h4, h5⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.collapsedQuotientRegime_signature_iff
        hit).2 ⟨h1, h4, h5⟩


/-- CollapsedAlienRegime cheaper-two-iff signature. -/
theorem collapsedAlienRegime_cheaperTwoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w))) ∧
        ¬ (CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ (QuotientUnique c) := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.collapsedAlienRegime_signature_iff
        hit).1 h
    have hcheap :
        weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
        hit).2 (Or.inl h)
    have htwo :
        ¬ (((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w))) :=
      (CGSevenRowSixRegimeObservableRecovery.not_two_single_iff_iff_six_regimes
        hit).2 (Or.inl h)
    exact ⟨hs.1, hcheap, htwo, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, -, h4, h5⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.collapsedAlienRegime_signature_iff
        hit).2 ⟨h1, h4, h5⟩


/-- ResidualUnpaidQuotientRegime cheaper-two-iff signature. -/
theorem residualUnpaidQuotientRegime_cheaperTwoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidQuotientRegime c w ↔
      ResidualRow c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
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
    have htwo :
        ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) :=
      (CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).2 (Or.inr (Or.inl h))
    exact ⟨hs.1, hcheap, htwo, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, -, h4, h5⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.residualUnpaidQuotientRegime_signature_iff
        hit).2 ⟨h1, h4, h5⟩


/-- ResidualUnpaidAlienRegime cheaper-two-iff signature. -/
theorem residualUnpaidAlienRegime_cheaperTwoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidAlienRegime c w ↔
      ResidualRow c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ (QuotientUnique c) := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.residualUnpaidAlienRegime_signature_iff
        hit).1 h
    have hcheap :
        weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inl h)))
    have htwo :
        ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) :=
      (CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inl h)))
    exact ⟨hs.1, hcheap, htwo, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, -, h4, h5⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.residualUnpaidAlienRegime_signature_iff
        hit).2 ⟨h1, h4, h5⟩


/-- ResidualQuotientRegime cheaper-two-iff signature. -/
theorem residualQuotientRegime_cheaperTwoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
        ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ (CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.residualQuotientRegime_signature_iff
        hit).1 h
    have hcheap :
        ¬ (weight c < weight (CGRowArithmetic.buyer w)) :=
      (CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).2 (Or.inr h)
    have htwo :
        ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) :=
      (CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inr h)))
    exact ⟨hs.1, hcheap, htwo, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, -, h4, h5⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.residualQuotientRegime_signature_iff
        hit).2 ⟨h1, h4, h5⟩


/-- ResidualAlienRegime cheaper-two-iff signature. -/
theorem residualAlienRegime_cheaperTwoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w))) ∧
        ¬ (CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ (QuotientUnique c) := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.residualAlienRegime_signature_iff
        hit).1 h
    have hcheap :
        weight c < weight (CGRowArithmetic.buyer w) :=
      (CGSevenRowSixRegimeObservableRecovery.cheaper_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inr h)))
    have htwo :
        ¬ (((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w))) :=
      (CGSevenRowSixRegimeObservableRecovery.not_two_single_iff_iff_six_regimes
        hit).2 (Or.inr h)
    exact ⟨hs.1, hcheap, htwo, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, -, h4, h5⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.residualAlienRegime_signature_iff
        hit).2 ⟨h1, h4, h5⟩


/-- Collapsed location with an unpaid-row witness
is impossible, at either cheaper, two-iff and
quotient status. -/
theorem collapsed_unpaid_cheaperTwoIff_signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧
        CGWitnessSufficiency.UnpaidRow c w) :=
  CGSevenRowSixRegimeSignatureRecovery.collapsed_and_unpaidRow_impossible
    hit

/-- No strict price advantage without the two
single iff statements together is impossible. -/
theorem not_cheaper_not_twoIff_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
        ¬ (((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)))) := by
  rintro ⟨hcheap, htwo⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).1 hcheap with h | h
  · exact htwo
      ((CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).2 (Or.inl h))
  · exact htwo
      ((CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inr h))))

/-- No strict price advantage with an unpaid-row
witness is impossible. -/
theorem not_cheaper_unpaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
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
    ¬ (¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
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

/-- A strict price advantage without the two single
iff statements, with an unpaid-row witness, is
impossible. -/
theorem cheaper_not_twoIff_unpaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w))) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  rintro ⟨-, htwo, hunpaid⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.not_two_single_iff_iff_six_regimes
        hit).1 htwo with h | h
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.collapsedAlienRegime_signature_iff
        hit).1 h).2.1 hunpaid
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.residualAlienRegime_signature_iff
        hit).1 h).2.1 hunpaid

/-- A strict price advantage without the two single
iff statements, with quotient uniqueness, is
impossible. -/
theorem cheaper_not_twoIff_quotient_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w))) ∧
        QuotientUnique c) := by
  rintro ⟨-, htwo, hquot⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.not_two_single_iff_iff_six_regimes
        hit).1 htwo with h | h
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.collapsedAlienRegime_signature_iff
        hit).1 h).2.2 hquot
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.residualAlienRegime_signature_iff
        hit).1 h).2.2 hquot

/-- A strict price advantage with the two single
iff statements but without an unpaid-row witness
is impossible. -/
theorem cheaper_twoIff_not_unpaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (weight c < weight (CGRowArithmetic.buyer w) ∧
        (((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w))) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  rintro ⟨hcheap, htwo, hunpaid⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).1 htwo with h | h | h | h
  · exact
      ((CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).2 (Or.inl h)) hcheap
  · exact hunpaid
      ((CGSevenRowSixRegimeSignatureRecovery.residualUnpaidQuotientRegime_signature_iff
        hit).1 h).2.1
  · exact hunpaid
      ((CGSevenRowSixRegimeSignatureRecovery.residualUnpaidAlienRegime_signature_iff
        hit).1 h).2.1
  · exact
      ((CGSevenRowSixRegimeObservableRecovery.not_cheaper_iff_six_regimes
        hit).2 (Or.inr h)) hcheap

/-- The six cheaper-two-iff signatures cover every
seven-row helper. -/
theorem cheaperTwoIff_signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
        ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ (CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) ∨
    (CollapsedClass c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w))) ∧
        ¬ (CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ (QuotientUnique c)) ∨
    (ResidualRow c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c) ∨
    (ResidualRow c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ (QuotientUnique c)) ∨
    (ResidualRow c w ∧
        ¬ (weight c < weight (CGRowArithmetic.buyer w)) ∧
        ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ (CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) ∨
    (ResidualRow c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w))) ∧
        ¬ (CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ (QuotientUnique c)) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_cheaperTwoIff_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_cheaperTwoIff_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_cheaperTwoIff_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_cheaperTwoIff_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_cheaperTwoIff_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_cheaperTwoIff_signature_iff
        hit).1 h.1)))))

#print axioms collapsedQuotientRegime_cheaperTwoIff_signature_iff
#print axioms collapsedAlienRegime_cheaperTwoIff_signature_iff
#print axioms residualUnpaidQuotientRegime_cheaperTwoIff_signature_iff
#print axioms residualUnpaidAlienRegime_cheaperTwoIff_signature_iff
#print axioms residualQuotientRegime_cheaperTwoIff_signature_iff
#print axioms residualAlienRegime_cheaperTwoIff_signature_iff
#print axioms collapsed_unpaid_cheaperTwoIff_signature_impossible
#print axioms not_cheaper_not_twoIff_impossible
#print axioms not_cheaper_unpaid_impossible
#print axioms not_cheaper_not_quotient_impossible
#print axioms cheaper_not_twoIff_unpaid_impossible
#print axioms cheaper_not_twoIff_quotient_impossible
#print axioms cheaper_twoIff_not_unpaid_impossible
#print axioms cheaperTwoIff_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeCheaperTwoIffSignatureRecovery
