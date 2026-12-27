import Collatz.Community.Ledger.CGSevenRowOwnerPaidFiveRegimes

/-! Decision form of the five-regime owner-Paid
classification for the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowOwnerPaidFiveRegimes`.  The five regimes
are named, shown pairwise exclusive on a seven-row
helper, and recovered from the observable data:
no discount gives a quotient-unique regime, a
discount with the single iff holding gives the
residual unpaid regime, and a discount with the
single iff failing gives an alien regime.  Whether
quotient uniqueness holds, whether an unpaid-row
or alien witness is satisfiable, the necessity
projection over all 71 forms, and the unconditional
full two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowOwnerPaidFiveRegimeDecision
open Row314BatchPointed (Discounted)
open CGWitnessQuotientUnique (QuotientUnique)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGAlienWitnessOwner (AlienWitnessOwner)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)

/-- Collapsed, row owner Paid, quotient-unique,
not discounted. -/
abbrev CollapsedQuotientRegime (c w : ℕ) : Prop :=
  CollapsedClass c w ∧ RowOwnerPaid c w ∧
    ¬ Discounted c ∧ QuotientUnique c

/-- Collapsed, row owner Paid, alien witness,
discounted. -/
abbrev CollapsedAlienRegime (c w : ℕ) : Prop :=
  CollapsedClass c w ∧ RowOwnerPaid c w ∧
    Discounted c ∧ (∃ h, AlienWitnessOwner h c w)

/-- Residual, row owner not Paid, unpaid-row
witness, discounted. -/
abbrev ResidualUnpaidRegime (c w : ℕ) : Prop :=
  ResidualRow c w ∧ ¬ RowOwnerPaid c w ∧
    CGWitnessSufficiency.UnpaidRow c w ∧ Discounted c

/-- Residual, row owner Paid, quotient-unique,
not discounted. -/
abbrev ResidualQuotientRegime (c w : ℕ) : Prop :=
  ResidualRow c w ∧ RowOwnerPaid c w ∧
    QuotientUnique c ∧ ¬ Discounted c

/-- Residual, row owner Paid, alien witness,
discounted. -/
abbrev ResidualAlienRegime (c w : ℕ) : Prop :=
  ResidualRow c w ∧ RowOwnerPaid c w ∧
    (∃ h, AlienWitnessOwner h c w) ∧ Discounted c

/-- Exactly one of the five named regimes holds
on a seven-row helper. -/
theorem five_regimes_exactly_one
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedQuotientRegime c w ∧
      ¬ CollapsedAlienRegime c w ∧
      ¬ ResidualUnpaidRegime c w ∧
      ¬ ResidualQuotientRegime c w ∧
      ¬ ResidualAlienRegime c w) ∨
    (CollapsedAlienRegime c w ∧
      ¬ CollapsedQuotientRegime c w ∧
      ¬ ResidualUnpaidRegime c w ∧
      ¬ ResidualQuotientRegime c w ∧
      ¬ ResidualAlienRegime c w) ∨
    (ResidualUnpaidRegime c w ∧
      ¬ CollapsedQuotientRegime c w ∧
      ¬ CollapsedAlienRegime c w ∧
      ¬ ResidualQuotientRegime c w ∧
      ¬ ResidualAlienRegime c w) ∨
    (ResidualQuotientRegime c w ∧
      ¬ CollapsedQuotientRegime c w ∧
      ¬ CollapsedAlienRegime c w ∧
      ¬ ResidualUnpaidRegime c w ∧
      ¬ ResidualAlienRegime c w) ∨
    (ResidualAlienRegime c w ∧
      ¬ CollapsedQuotientRegime c w ∧
      ¬ CollapsedAlienRegime c w ∧
      ¬ ResidualUnpaidRegime c w ∧
      ¬ ResidualQuotientRegime c w) := by
  have hloc : ¬ (CollapsedClass c w ∧ ResidualRow c w) :=
    fun h => CGResidualRowPartition.not_collapsed_and_residual
      h.1 h.2
  rcases CGSevenRowOwnerPaidFiveRegimes.sevenRow_ownerPaid_five_regimes
      hit with h | h | h | h | h
  · exact Or.inl ⟨h,
      fun g => h.2.2.1 g.2.2.1,
      fun g => hloc ⟨h.1, g.1⟩,
      fun g => hloc ⟨h.1, g.1⟩,
      fun g => hloc ⟨h.1, g.1⟩⟩
  · exact Or.inr (Or.inl ⟨h,
      fun g => g.2.2.1 h.2.2.1,
      fun g => hloc ⟨h.1, g.1⟩,
      fun g => hloc ⟨h.1, g.1⟩,
      fun g => hloc ⟨h.1, g.1⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h,
      fun g => hloc ⟨g.1, h.1⟩,
      fun g => hloc ⟨g.1, h.1⟩,
      fun g => h.2.1 g.2.1,
      fun g => h.2.1 g.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h,
      fun g => hloc ⟨g.1, h.1⟩,
      fun g => hloc ⟨g.1, h.1⟩,
      fun g => g.2.1 h.2.1,
      fun g => h.2.2.2 g.2.2.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h,
      fun g => hloc ⟨g.1, h.1⟩,
      fun g => hloc ⟨g.1, h.1⟩,
      fun g => g.2.1 h.2.1,
      fun g => g.2.2.2 h.2.2.2⟩)))

/-- No discount on a seven-row helper gives a
quotient-unique regime, collapsed or residual. -/
theorem quotient_regime_of_not_discounted
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hnotdisc : ¬ Discounted c) :
    CollapsedQuotientRegime c w ∨
      ResidualQuotientRegime c w := by
  rcases CGSevenRowOwnerPaidFiveRegimes.sevenRow_ownerPaid_five_regimes
      hit with h | h | h | h | h
  · exact Or.inl h
  · exact absurd h.2.2.1 hnotdisc
  · exact absurd h.2.2.2 hnotdisc
  · exact Or.inr h
  · exact absurd h.2.2.2 hnotdisc

/-- A discount with the discounted single iff
holding on a seven-row helper gives the residual
unpaid regime. -/
theorem residual_unpaid_regime_of_discounted_and_single_iff
    {c w : ℕ} (_hit : CGSevenRowPriceIff.SevenRow c w)
    (hdisc : Discounted c)
    (hsingle : Discounted c ↔
      CGWitnessSufficiency.UnpaidRow c w) :
    ResidualUnpaidRegime c w := by
  have hunpaid := hsingle.1 hdisc
  have hnotpaid : ¬ RowOwnerPaid c w :=
    fun hpaid =>
      CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        hpaid hunpaid
  have hresidual : ResidualRow c w :=
    (CGSevenRowOwnerPaidLocation.not_rowOwnerPaid_iff_residual_and_unpaidRow.1
      hnotpaid).1
  exact ⟨hresidual, hnotpaid, hunpaid, hdisc⟩

/-- A discount with the discounted single iff
failing on a seven-row helper gives an alien
regime, collapsed or residual. -/
theorem alien_regime_of_discounted_and_not_single_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hdisc : Discounted c)
    (hnotsingle : ¬ (Discounted c ↔
      CGWitnessSufficiency.UnpaidRow c w)) :
    CollapsedAlienRegime c w ∨ ResidualAlienRegime c w := by
  rcases CGSevenRowOwnerPaidFiveRegimes.sevenRow_ownerPaid_five_regimes
      hit with h | h | h | h | h
  · exact absurd hdisc h.2.2.1
  · exact Or.inl h
  · exact absurd ⟨fun _ => h.2.2.1,
      fun _ => hdisc⟩ hnotsingle
  · exact absurd hdisc h.2.2.2
  · exact Or.inr h

#print axioms five_regimes_exactly_one
#print axioms quotient_regime_of_not_discounted
#print axioms residual_unpaid_regime_of_discounted_and_single_iff
#print axioms alien_regime_of_discounted_and_not_single_iff

end CollatzConjecture.CGSevenRowOwnerPaidFiveRegimeDecision
