import Collatz.Community.Ledger.CGSevenRowSixRegimeSignatureRecovery
import Collatz.Community.Ledger.CGSevenRowSixRegimeObservableRecovery

/-! Single-iff signature recovery for the six
regimes of the conditional discount test (notes
n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowSixRegimeSignatureRecovery` and
`CGSevenRowSixRegimeObservableRecovery`.  On a
seven-row helper each of the six regimes is
recovered from its signature: location (collapsed
or residual), discounted single-iff status,
unpaid-row status, and quotient uniqueness
status.  The six signatures are distinct and cover
every possibility; the remaining signature
combinations are impossible, grouped as: collapsed
with an unpaid-row witness; failure of the
discounted single iff with an unpaid-row witness;
failure of the discounted single iff with quotient
uniqueness; and the discounted single iff without
quotient uniqueness and without an unpaid-row
witness.  Whether quotient uniqueness holds,
whether an unpaid-row or alien witness is
satisfiable, the necessity projection over all 71
forms, and the unconditional full two iff
statements remain open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeSingleIffSignatureRecovery
open Row314BatchPointed (Discounted)
open CGWitnessQuotientUnique (QuotientUnique)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualQuotientRegime ResidualAlienRegime)
open CGSevenRowSixRegimeSplit
  (ResidualUnpaidQuotientRegime
   ResidualUnpaidAlienRegime)


/-- CollapsedQuotientRegime single-iff signature. -/
theorem collapsedQuotientRegime_singleIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧
        (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.collapsedQuotientRegime_signature_iff
        hit).1 h
    have hsingle :
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) :=
      (CGSevenRowSixRegimeObservableRecovery.discounted_single_iff_iff_six_regimes
        hit).2 (Or.inl h)
    exact ⟨hs.1, hsingle, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.collapsedQuotientRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩


/-- CollapsedAlienRegime single-iff signature. -/
theorem collapsedAlienRegime_singleIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧
        ¬ (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.collapsedAlienRegime_signature_iff
        hit).1 h
    have hsingle :
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) :=
      (CGSevenRowSixRegimeObservableRecovery.not_discounted_single_iff_iff_six_regimes
        hit).2 (Or.inl h)
    exact ⟨hs.1, hsingle, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.collapsedAlienRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩


/-- ResidualUnpaidQuotientRegime single-iff signature. -/
theorem residualUnpaidQuotientRegime_singleIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidQuotientRegime c w ↔
      ResidualRow c w ∧
        (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.residualUnpaidQuotientRegime_signature_iff
        hit).1 h
    have hsingle :
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) :=
      (CGSevenRowSixRegimeObservableRecovery.discounted_single_iff_iff_six_regimes
        hit).2 (Or.inr (Or.inl h))
    exact ⟨hs.1, hsingle, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.residualUnpaidQuotientRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩


/-- ResidualUnpaidAlienRegime single-iff signature. -/
theorem residualUnpaidAlienRegime_singleIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidAlienRegime c w ↔
      ResidualRow c w ∧
        (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.residualUnpaidAlienRegime_signature_iff
        hit).1 h
    have hsingle :
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) :=
      (CGSevenRowSixRegimeObservableRecovery.discounted_single_iff_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inl h)))
    exact ⟨hs.1, hsingle, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.residualUnpaidAlienRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩


/-- ResidualQuotientRegime single-iff signature. -/
theorem residualQuotientRegime_singleIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧
        (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.residualQuotientRegime_signature_iff
        hit).1 h
    have hsingle :
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) :=
      (CGSevenRowSixRegimeObservableRecovery.discounted_single_iff_iff_six_regimes
        hit).2 (Or.inr (Or.inr (Or.inr h)))
    exact ⟨hs.1, hsingle, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.residualQuotientRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩


/-- ResidualAlienRegime single-iff signature. -/
theorem residualAlienRegime_singleIff_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧
        ¬ (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c := by
  constructor
  · intro h
    have hs :=
      (CGSevenRowSixRegimeSignatureRecovery.residualAlienRegime_signature_iff
        hit).1 h
    have hsingle :
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) :=
      (CGSevenRowSixRegimeObservableRecovery.not_discounted_single_iff_iff_six_regimes
        hit).2 (Or.inr h)
    exact ⟨hs.1, hsingle, hs.2.1, hs.2.2⟩
  · rintro ⟨h1, -, h3, h4⟩
    exact
      (CGSevenRowSixRegimeSignatureRecovery.residualAlienRegime_signature_iff
        hit).2 ⟨h1, h3, h4⟩

/-- Collapsed location with an unpaid-row witness
is impossible, at either single-iff and quotient
status. -/
theorem collapsed_unpaid_singleIff_signature_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (CollapsedClass c w ∧
        CGWitnessSufficiency.UnpaidRow c w) :=
  CGSevenRowSixRegimeSignatureRecovery.collapsed_and_unpaidRow_impossible
    hit

/-- Failure of the discounted single iff with an
unpaid-row witness is impossible. -/
theorem not_singleIff_unpaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CGWitnessSufficiency.UnpaidRow c w) := by
  rintro ⟨hsingle, hunpaid⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.not_discounted_single_iff_iff_six_regimes
        hit).1 hsingle with h | h
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.collapsedAlienRegime_signature_iff
        hit).1 h).2.1 hunpaid
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.residualAlienRegime_signature_iff
        hit).1 h).2.1 hunpaid

/-- Failure of the discounted single iff with
quotient uniqueness is impossible. -/
theorem not_singleIff_quotient_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        QuotientUnique c) := by
  rintro ⟨hsingle, hquot⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.not_discounted_single_iff_iff_six_regimes
        hit).1 hsingle with h | h
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.collapsedAlienRegime_signature_iff
        hit).1 h).2.2 hquot
  · exact
      ((CGSevenRowSixRegimeSignatureRecovery.residualAlienRegime_signature_iff
        hit).1 h).2.2 hquot

/-- The discounted single iff without quotient
uniqueness and without an unpaid-row witness is
impossible. -/
theorem singleIff_not_quotient_not_unpaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        ¬ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  rintro ⟨hsingle, hquot, hunpaid⟩
  rcases
      (CGSevenRowSixRegimeObservableRecovery.discounted_single_iff_iff_six_regimes
        hit).1 hsingle with h | h | h | h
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


/-- The six single-iff signatures cover every
seven-row helper. -/
theorem singleIff_signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧
      (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      QuotientUnique c) ∨
    (CollapsedClass c w ∧
      ¬ (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧
      (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
      CGWitnessSufficiency.UnpaidRow c w ∧
      QuotientUnique c) ∨
    (ResidualRow c w ∧
      (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
      CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ QuotientUnique c) ∨
    (ResidualRow c w ∧
      (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      QuotientUnique c) ∨
    (ResidualRow c w ∧
      ¬ (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ QuotientUnique c) := by
  rcases CGSevenRowSixRegimeSplit.six_regimes_exactly_one
      hit with h | h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_singleIff_signature_iff
        hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_singleIff_signature_iff
        hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidQuotientRegime_singleIff_signature_iff
        hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualUnpaidAlienRegime_singleIff_signature_iff
        hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_singleIff_signature_iff
        hit).1 h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_singleIff_signature_iff
        hit).1 h.1)))))


#print axioms collapsedQuotientRegime_singleIff_signature_iff
#print axioms collapsedAlienRegime_singleIff_signature_iff
#print axioms residualUnpaidQuotientRegime_singleIff_signature_iff
#print axioms residualUnpaidAlienRegime_singleIff_signature_iff
#print axioms residualQuotientRegime_singleIff_signature_iff
#print axioms residualAlienRegime_singleIff_signature_iff
#print axioms collapsed_unpaid_singleIff_signature_impossible
#print axioms not_singleIff_unpaid_impossible
#print axioms not_singleIff_quotient_impossible
#print axioms singleIff_not_quotient_not_unpaid_impossible
#print axioms singleIff_signature_cover

end CollatzConjecture.CGSevenRowSixRegimeSingleIffSignatureRecovery
