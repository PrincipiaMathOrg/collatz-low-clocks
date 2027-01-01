import Collatz.Community.Ledger.CGSevenRowFiveRegimeSingleIffPairRecovery

/-! Two-iff pair recovery for the five named
regimes of the conditional discount test (notes
n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowFiveRegimeSingleIffPairRecovery`.  On a
seven-row helper, whether both single iff statements
together hold, together with location or row-owner
Paid status, recovers the named regime(s); failure
of the two together with row owner not Paid is
impossible.  Whether quotient uniqueness holds,
whether an unpaid-row or alien witness is
satisfiable, the necessity projection over all 71
forms, and the unconditional full two iff
statements remain open. -/
namespace CollatzConjecture.CGSevenRowFiveRegimeTwoIffPairRecovery
open Row314BatchPointed (Discounted weight)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualUnpaidRegime ResidualQuotientRegime
   ResidualAlienRegime)

/-- The cheaper single iff follows from the
discounted single iff on a seven-row helper. -/
theorem cheaper_single_of_discounted_single
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (h : Discounted c ↔
      CGWitnessSufficiency.UnpaidRow c w) :
    weight c < weight (CGRowArithmetic.buyer w) ↔
      CGWitnessSufficiency.UnpaidRow c w := by
  rw [← CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit]
  exact h

/-- Failure of the two single iff statements
together implies failure of the discounted one. -/
theorem not_discounted_single_of_not_two
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (h : ¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w))) :
    ¬ (Discounted c ↔
      CGWitnessSufficiency.UnpaidRow c w) :=
  fun hdisc => h ⟨hdisc,
    cheaper_single_of_discounted_single hit hdisc⟩

/-- Both single iff statements together at collapsed location is exactly the collapsed quotient regime. -/
theorem two_iff_and_collapsed_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        CollapsedClass c w) ↔
      CollapsedQuotientRegime c w := by
  constructor
  · rintro ⟨htwo, hcond⟩
    exact (CGSevenRowFiveRegimeSingleIffPairRecovery.discounted_single_iff_and_collapsed_iff
      hit).1 ⟨htwo.1, hcond⟩
  · intro h
    obtain ⟨hdisc, hcond⟩ :=
      (CGSevenRowFiveRegimeSingleIffPairRecovery.discounted_single_iff_and_collapsed_iff
        hit).2 h
    exact ⟨⟨hdisc,
      cheaper_single_of_discounted_single hit hdisc⟩,
      hcond⟩

/-- Failure of the two single iff statements together at collapsed location is exactly the collapsed alien regime. -/
theorem not_two_iff_and_collapsed_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        CollapsedClass c w) ↔
      CollapsedAlienRegime c w := by
  constructor
  · rintro ⟨hnottwo, hcond⟩
    exact (CGSevenRowFiveRegimeSingleIffPairRecovery.not_discounted_single_iff_and_collapsed_iff
      hit).1 ⟨not_discounted_single_of_not_two hit hnottwo,
        hcond⟩
  · intro h
    obtain ⟨hnotdisc, hcond⟩ :=
      (CGSevenRowFiveRegimeSingleIffPairRecovery.not_discounted_single_iff_and_collapsed_iff
        hit).2 h
    exact ⟨fun htwo => hnotdisc htwo.1, hcond⟩

/-- Both single iff statements together at residual location is exactly the residual unpaid or residual quotient regime. -/
theorem two_iff_and_residual_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        ResidualRow c w) ↔
      ResidualUnpaidRegime c w ∨
        ResidualQuotientRegime c w := by
  constructor
  · rintro ⟨htwo, hcond⟩
    exact (CGSevenRowFiveRegimeSingleIffPairRecovery.discounted_single_iff_and_residual_iff
      hit).1 ⟨htwo.1, hcond⟩
  · intro h
    obtain ⟨hdisc, hcond⟩ :=
      (CGSevenRowFiveRegimeSingleIffPairRecovery.discounted_single_iff_and_residual_iff
        hit).2 h
    exact ⟨⟨hdisc,
      cheaper_single_of_discounted_single hit hdisc⟩,
      hcond⟩

/-- Failure of the two single iff statements together at residual location is exactly the residual alien regime. -/
theorem not_two_iff_and_residual_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        ResidualRow c w) ↔
      ResidualAlienRegime c w := by
  constructor
  · rintro ⟨hnottwo, hcond⟩
    exact (CGSevenRowFiveRegimeSingleIffPairRecovery.not_discounted_single_iff_and_residual_iff
      hit).1 ⟨not_discounted_single_of_not_two hit hnottwo,
        hcond⟩
  · intro h
    obtain ⟨hnotdisc, hcond⟩ :=
      (CGSevenRowFiveRegimeSingleIffPairRecovery.not_discounted_single_iff_and_residual_iff
        hit).2 h
    exact ⟨fun htwo => hnotdisc htwo.1, hcond⟩

/-- Both single iff statements together with row owner Paid is exactly a quotient regime. -/
theorem two_iff_and_rowOwnerPaid_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        RowOwnerPaid c w) ↔
      CollapsedQuotientRegime c w ∨
        ResidualQuotientRegime c w := by
  constructor
  · rintro ⟨htwo, hcond⟩
    exact (CGSevenRowFiveRegimeSingleIffPairRecovery.discounted_single_iff_and_rowOwnerPaid_iff
      hit).1 ⟨htwo.1, hcond⟩
  · intro h
    obtain ⟨hdisc, hcond⟩ :=
      (CGSevenRowFiveRegimeSingleIffPairRecovery.discounted_single_iff_and_rowOwnerPaid_iff
        hit).2 h
    exact ⟨⟨hdisc,
      cheaper_single_of_discounted_single hit hdisc⟩,
      hcond⟩

/-- Both single iff statements together with row owner not Paid is exactly the residual unpaid regime. -/
theorem two_iff_and_not_rowOwnerPaid_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ RowOwnerPaid c w) ↔
      ResidualUnpaidRegime c w := by
  constructor
  · rintro ⟨htwo, hcond⟩
    exact (CGSevenRowFiveRegimeSingleIffPairRecovery.discounted_single_iff_and_not_rowOwnerPaid_iff
      hit).1 ⟨htwo.1, hcond⟩
  · intro h
    obtain ⟨hdisc, hcond⟩ :=
      (CGSevenRowFiveRegimeSingleIffPairRecovery.discounted_single_iff_and_not_rowOwnerPaid_iff
        hit).2 h
    exact ⟨⟨hdisc,
      cheaper_single_of_discounted_single hit hdisc⟩,
      hcond⟩

/-- Failure of the two single iff statements
together with row owner not Paid is impossible on
a seven-row helper. -/
theorem not_two_iff_and_not_rowOwnerPaid_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ ((Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (weight c < weight (CGRowArithmetic.buyer w) ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ RowOwnerPaid c w) := by
  rintro ⟨hnottwo, hnotpaid⟩
  exact CGSevenRowFiveRegimeSingleIffPairRecovery.not_discounted_single_iff_and_not_rowOwnerPaid_impossible
    hit ⟨not_discounted_single_of_not_two hit hnottwo,
      hnotpaid⟩

#print axioms cheaper_single_of_discounted_single
#print axioms not_discounted_single_of_not_two
#print axioms two_iff_and_collapsed_iff
#print axioms not_two_iff_and_collapsed_iff
#print axioms two_iff_and_residual_iff
#print axioms not_two_iff_and_residual_iff
#print axioms two_iff_and_rowOwnerPaid_iff
#print axioms two_iff_and_not_rowOwnerPaid_iff
#print axioms not_two_iff_and_not_rowOwnerPaid_impossible

end CollatzConjecture.CGSevenRowFiveRegimeTwoIffPairRecovery
