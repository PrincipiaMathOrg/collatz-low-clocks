import Collatz.Community.Ledger.CGSevenRowFiveRegimeTwoIffPairRecovery

/-! Three-observable signature recovery for the
five named regimes of the conditional discount
test (notes n-2d3dd0019b, n-43c0fecfba),
continuing
`CGSevenRowFiveRegimeTwoIffPairRecovery`.  On a
seven-row helper each named regime is recovered
from its full signature: location (collapsed or
residual), Discounted status, and discounted
single-iff status.  The five signatures are
distinct, they cover every possibility, and the
three remaining signature combinations are
impossible.  Whether quotient uniqueness holds,
whether an unpaid-row or alien witness is
satisfiable, the necessity projection over all 71
forms, and the unconditional full two iff
statements remain open. -/
namespace CollatzConjecture.CGSevenRowFiveRegimeSignatureRecovery
open Row314BatchPointed (Discounted)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualUnpaidRegime ResidualQuotientRegime
   ResidualAlienRegime)

/-- Collapsed quotient signature: collapsed, no
discount, single iff holds. -/
theorem collapsedQuotientRegime_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedQuotientRegime c w ↔
      CollapsedClass c w ∧ ¬ Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    obtain ⟨hcoll, hnotdisc⟩ :=
      (CGSevenRowFiveRegimeObservable.collapsedQuotientRegime_iff
        hit).1 h
    exact ⟨hcoll, hnotdisc,
      ((CGSevenRowFiveRegimeSingleIffPairRecovery.discounted_single_iff_and_collapsed_iff
        hit).2 h).1⟩
  · rintro ⟨hcoll, hnotdisc, -⟩
    exact (CGSevenRowFiveRegimeObservable.collapsedQuotientRegime_iff
      hit).2 ⟨hcoll, hnotdisc⟩

/-- Collapsed alien signature: collapsed,
discount, single iff fails. -/
theorem collapsedAlienRegime_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CollapsedAlienRegime c w ↔
      CollapsedClass c w ∧ Discounted c ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    obtain ⟨hcoll, hdisc⟩ :=
      (CGSevenRowFiveRegimeObservable.collapsedAlienRegime_iff
        hit).1 h
    exact ⟨hcoll, hdisc,
      ((CGSevenRowFiveRegimeSingleIffPairRecovery.not_discounted_single_iff_and_collapsed_iff
        hit).2 h).1⟩
  · rintro ⟨hcoll, hdisc, -⟩
    exact (CGSevenRowFiveRegimeObservable.collapsedAlienRegime_iff
      hit).2 ⟨hcoll, hdisc⟩

/-- Residual unpaid signature: residual,
discount, single iff holds. -/
theorem residualUnpaidRegime_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualUnpaidRegime c w ↔
      ResidualRow c w ∧ Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    obtain ⟨hres, hdisc, -⟩ :=
      (CGSevenRowFiveRegimeObservable.residualUnpaidRegime_iff
        hit).1 h
    exact ⟨hres, hdisc,
      ((CGSevenRowFiveRegimeObservable.residualUnpaidRegime_iff_discounted_and_single_iff
        hit).1 h).2⟩
  · rintro ⟨-, hdisc, hsingle⟩
    exact (CGSevenRowFiveRegimeObservable.residualUnpaidRegime_iff_discounted_and_single_iff
      hit).2 ⟨hdisc, hsingle⟩

/-- Residual quotient signature: residual, no
discount, single iff holds. -/
theorem residualQuotientRegime_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualQuotientRegime c w ↔
      ResidualRow c w ∧ ¬ Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    obtain ⟨hres, hnotdisc⟩ :=
      (CGSevenRowFiveRegimeObservable.residualQuotientRegime_iff
        hit).1 h
    have hsingle :=
      ((CGSevenRowFiveRegimeSingleIffPairRecovery.discounted_single_iff_and_residual_iff
        hit).2 (Or.inr h)).1
    exact ⟨hres, hnotdisc, hsingle⟩
  · rintro ⟨hres, hnotdisc, -⟩
    exact (CGSevenRowFiveRegimeObservable.residualQuotientRegime_iff
      hit).2 ⟨hres, hnotdisc⟩

/-- Residual alien signature: residual,
discount, single iff fails. -/
theorem residualAlienRegime_signature_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ResidualAlienRegime c w ↔
      ResidualRow c w ∧ Discounted c ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro h
    obtain ⟨hres, hdisc, -⟩ :=
      (CGSevenRowFiveRegimeObservable.residualAlienRegime_iff
        hit).1 h
    exact ⟨hres, hdisc,
      ((CGSevenRowFiveRegimeSingleIffPairRecovery.not_discounted_single_iff_and_residual_iff
        hit).2 h).1⟩
  · rintro ⟨hres, -, hnotsingle⟩
    exact (CGSevenRowFiveRegimeSingleIffPairRecovery.not_discounted_single_iff_and_residual_iff
      hit).1 ⟨hnotsingle, hres⟩

/-- No discount together with failure of the
discounted single iff is impossible on a
seven-row helper, at either location. -/
theorem not_discounted_and_not_single_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (¬ Discounted c ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) := by
  rintro ⟨hnotdisc, hnotsingle⟩
  rcases CGSevenRowOwnerPaidFiveRegimeDecision.quotient_regime_of_not_discounted
      hit hnotdisc with h | h
  · exact hnotsingle
      ((collapsedQuotientRegime_signature_iff hit).1 h).2.2
  · exact hnotsingle
      ((residualQuotientRegime_signature_iff hit).1 h).2.2

/-- Discount and the discounted single iff
together at collapsed location is impossible on
a seven-row helper. -/
theorem discounted_and_single_and_collapsed_impossible
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        CollapsedClass c w) := by
  rintro ⟨hdisc, hsingle, hcoll⟩
  have hru :=
    (CGSevenRowFiveRegimeObservable.residualUnpaidRegime_iff_discounted_and_single_iff
      hit).2 ⟨hdisc, hsingle⟩
  exact CGResidualRowPartition.not_collapsed_and_residual
    hcoll ((residualUnpaidRegime_signature_iff hit).1 hru).1

/-- The five signatures cover every seven-row
helper: one of the five signature conjunctions
always holds. -/
theorem signature_cover
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧ ¬ Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∨
    (CollapsedClass c w ∧ Discounted c ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∨
    (ResidualRow c w ∧ Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∨
    (ResidualRow c w ∧ ¬ Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∨
    (ResidualRow c w ∧ Discounted c ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) := by
  rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
      hit with h | h | h | h | h
  · exact Or.inl
      ((collapsedQuotientRegime_signature_iff hit).1 h.1)
  · exact Or.inr (Or.inl
      ((collapsedAlienRegime_signature_iff hit).1 h.1))
  · exact Or.inr (Or.inr (Or.inl
      ((residualUnpaidRegime_signature_iff hit).1 h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((residualQuotientRegime_signature_iff hit).1 h.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ((residualAlienRegime_signature_iff hit).1 h.1))))

#print axioms collapsedQuotientRegime_signature_iff
#print axioms collapsedAlienRegime_signature_iff
#print axioms residualUnpaidRegime_signature_iff
#print axioms residualQuotientRegime_signature_iff
#print axioms residualAlienRegime_signature_iff
#print axioms not_discounted_and_not_single_impossible
#print axioms discounted_and_single_and_collapsed_impossible
#print axioms signature_cover

end CollatzConjecture.CGSevenRowFiveRegimeSignatureRecovery
