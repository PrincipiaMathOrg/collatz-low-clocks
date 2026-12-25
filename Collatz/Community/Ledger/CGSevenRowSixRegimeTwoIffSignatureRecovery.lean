import Collatz.Community.Ledger.CGSevenRowSixRegimeSignatureRecovery
import Collatz.Community.Ledger.CGSevenRowSixRegimeObservableRecovery

/-! Two-iff signature recovery for the six
regimes of the conditional discount test (notes
n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowSixRegimeSignatureRecovery` and
`CGSevenRowSixRegimeObservableRecovery`.  On a
seven-row helper each of the six regimes is
recovered from its signature: location (collapsed
or residual), status of the two single iff
statements together, unpaid-row status, and
quotient uniqueness status.  The six signatures
are distinct and cover every possibility; the
remaining signature combinations are impossible,
grouped as: collapsed with an unpaid-row witness;
failure of the two single iff statements together
with an unpaid-row witness; failure of the two
single iff statements together with quotient
uniqueness; and the two single iff statements
together without quotient uniqueness and without
an unpaid-row witness.  Whether quotient
uniqueness holds, whether an unpaid-row or alien
witness is satisfiable, the necessity projection
over all 71 forms, and the unconditional full two
iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeTwoIffSignatureRecovery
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


/-- CollapsedQuotientRegime two-iff signature. -/
theorem collapsedQuotientRegime_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧
        ((Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.collapsedQuotientRegime_signature_iff
        hit).1 h
    have htwo :
        ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) :=
      (CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).2 (Or.inl h)
    exact ⟨hs.1, htwo, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.collapsedQuotientRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩


/-- CollapsedAlienRegime two-iff signature. -/
theorem collapsedAlienRegime_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧
        ¬ ((Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.collapsedAlienRegime_signature_iff
        hit).1 h
    have htwo :
        ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) :=
      (CGSevenRowSixRegimeObservableRecovery.not_two_single_iff_iff_six_regimes
        hit).2 (Or.inl h)
    exact ⟨hs.1, htwo, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.collapsedAlienRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩


/-- ResidualUnpaidQuotientRegime two-iff signature. -/
theorem residualUnpaidQuotientRegime_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidQuotientRegime c w ↔
      ResidualRow c w ∧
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
    have htwo :
        ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) :=
      (CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).2 (Or.inr (Or.inl h))
    exact ⟨hs.1, htwo, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.residualUnpaidQuotientRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩


/-- ResidualUnpaidAlienRegime two-iff signature. -/
theorem residualUnpaidAlienRegime_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidAlienRegime c w ↔
      ResidualRow c w ∧
        ((Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.residualUnpaidAlienRegime_signature_iff
        hit).1 h
    have htwo :
        ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) :=
      (CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inl h)))
    exact ⟨hs.1, htwo, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.residualUnpaidAlienRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩


/-- ResidualQuotientRegime two-iff signature. -/
theorem residualQuotientRegime_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧
        ((Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.residualQuotientRegime_signature_iff
        hit).1 h
    have htwo :
        ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) :=
      (CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inr h)))
    exact ⟨hs.1, htwo, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.residualQuotientRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩


/-- ResidualAlienRegime two-iff signature. -/
theorem residualAlienRegime_twoIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧
        ¬ ((Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.residualAlienRegime_signature_iff
        hit).1 h
    have htwo :
        ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) :=
      (CGSevenRowSixRegimeObservableRecovery.not_two_single_iff_iff_six_regimes
        hit).2 (Or.inr h)
    exact ⟨hs.1, htwo, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.residualAlienRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩

/-- Collapsed location with an unpaid-row witness
is impossible, at either two-iff and quotient
status. -/
theorem collapsed_unpaid_twoIff_signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧
        CGWitnessSufficiency.UnpaidRow c w) :=
  CGSevenRowSixRegimeSignatureRecovery.collapsed_and_unpaidRow_impossible
    hit

/-- Failure of the two single iff statements together with an
unpaid-row witness is impossible. -/
theorem not_twoIff_unpaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  rintro ⟨htwo, hunpaid⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.not_two_single_iff_iff_six_regimes
        hit).1 htwo with h | h
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.collapsedAlienRegime_signature_iff
        hit).1 h).2.1 hunpaid
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.residualAlienRegime_signature_iff
        hit).1 h).2.1 hunpaid

/-- Failure of the two single iff statements together with
quotient uniqueness is impossible. -/
theorem not_twoIff_quotient_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        QuotientUnique c) := by
  rintro ⟨htwo, hquot⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.not_two_single_iff_iff_six_regimes
        hit).1 htwo with h | h
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.collapsedAlienRegime_signature_iff
        hit).1 h).2.2 hquot
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.residualAlienRegime_signature_iff
        hit).1 h).2.2 hquot

/-- The two single iff statements together without quotient
uniqueness and without an unpaid-row witness is
impossible. -/
theorem twoIff_not_quotient_not_unpaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
          (weight c < weight (CGRowArithmetic.buyer w) ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  rintro ⟨htwo, hquot, hunpaid⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.two_single_iff_iff_six_regimes
        hit).1 htwo with h | h | h | h
  · exact hquot
      ((CGSevenRowSixRegimeSignatureRecovery.collapsedQuotientRegime_signature_iff
        hit).1 h).2.2
  · exact hquot
      ((CGSevenRowSixRegimeSignatureRecovery.residualUnpaidQuotientRegime_signature_iff
        hit).1 h).2.2
  · exact hunpaid
      ((CGSevenRowSixRegimeSignatureRecovery.residualUnpaidAlienRegime_signature_iff
        hit).1 h).2.1
  · exact hquot
      ((CGSevenRowSixRegimeSignatureRecovery.residualQuotientRegime_signature_iff
        hit).1 h).2.2


/-- The six two-iff signatures cover every
seven-row helper. -/
theorem twoIff_signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧
      ((Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      QuotientUnique c) ∨
    (CollapsedClass c w ∧
      ¬ ((Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧
      ((Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      CGWitnessSufficiency.UnpaidRow c w ∧
      QuotientUnique c) ∨
    (ResidualRow c w ∧
      ((Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧
      ((Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      QuotientUnique c) ∨
    (ResidualRow c w ∧
      ¬ ((Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ QuotientUnique c) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_twoIff_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_twoIff_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_twoIff_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_twoIff_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_twoIff_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_twoIff_signature_iff
        hit).1 h.1)))))


#print axioms collapsedQuotientRegime_twoIff_signature_iff
#print axioms collapsedAlienRegime_twoIff_signature_iff
#print axioms residualUnpaidQuotientRegime_twoIff_signature_iff
#print axioms residualUnpaidAlienRegime_twoIff_signature_iff
#print axioms residualQuotientRegime_twoIff_signature_iff
#print axioms residualAlienRegime_twoIff_signature_iff
#print axioms collapsed_unpaid_twoIff_signature_impossible
#print axioms not_twoIff_unpaid_impossible
#print axioms not_twoIff_quotient_impossible
#print axioms twoIff_not_quotient_not_unpaid_impossible
#print axioms twoIff_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeTwoIffSignatureRecovery
