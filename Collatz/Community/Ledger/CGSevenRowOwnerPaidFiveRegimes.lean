import Collatz.Community.Ledger.CGSevenRowOwnerPaidObservable

/-! Five-regime owner-Paid classification for the conditional
discount test (notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowOwnerPaidObservable`.  A collapsed helper has row
owner Paid and is in exactly one of the quotient-unique /
no-discount / single-iff regime or the alien / discounted /
single-iff-failing regime.  A residual helper is in exactly
one of three regimes: row owner not Paid with an unpaid-row
witness, row owner Paid quotient-unique with no discount, or
row owner Paid alien discounted.  Hence every seven-row helper
lies in one of five location/owner-Paid regimes.  Whether
quotient uniqueness holds, whether an unpaid-row or alien
witness is satisfiable, the necessity projection over all 71
forms, and the unconditional full two iff statements remain
open. -/
namespace CollatzConjecture.CGSevenRowOwnerPaidFiveRegimes
open Row314BatchPointed (Discounted)
open CGWitnessQuotientUnique (QuotientUnique)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGAlienWitnessOwner (AlienWitnessOwner)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)

/-- A collapsed helper is in exactly one owner-Paid regime:
quotient-unique, not discounted, discounted single iff holds;
or alien, discounted, discounted single iff fails.  In both
cases the matching row owner is Paid. -/
theorem collapsed_ownerPaid_dichotomy
    {c w : ℕ} (collapsed : CollapsedClass c w) :
    ((RowOwnerPaid c w ∧ ¬ Discounted c ∧ QuotientUnique c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ (RowOwnerPaid c w ∧ Discounted c ∧
        (∃ h, AlienWitnessOwner h c w) ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w))) ∨
    ((RowOwnerPaid c w ∧ Discounted c ∧
        (∃ h, AlienWitnessOwner h c w) ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ (RowOwnerPaid c w ∧ ¬ Discounted c ∧
        QuotientUnique c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w))) := by
  have hit :=
    CGCollapsedClassTwoIff.sevenRow_of_collapsedClass collapsed
  have hpaid :=
    CGSevenRowOwnerPaidLocation.rowOwnerPaid_of_collapsedClass
      collapsed
  by_cases hdisc : Discounted c
  · have halien :=
      ((CGSevenRowOwnerPaidLocation.collapsed_and_discounted_iff_alien).1
        ⟨collapsed, hdisc⟩).2.1
    have hnotsingle :=
      ((CGSevenRowOwnerPaidObservable.rowOwnerPaid_and_discounted_iff
        hit).1 ⟨hpaid, hdisc⟩).2.2
    exact Or.inr ⟨⟨hpaid, hdisc, halien, hnotsingle⟩,
      fun h => h.2.1 hdisc⟩
  · have hquot :=
      ((CGSevenRowOwnerPaidLocation.collapsed_and_not_discounted_iff_quotientUnique).1
        ⟨collapsed, hdisc⟩).2.1
    have hsingle :=
      ((CGSevenRowOwnerPaidObservable.rowOwnerPaid_and_not_discounted_iff
        hit).1 ⟨hpaid, hdisc⟩).2.2
    exact Or.inl ⟨⟨hpaid, hdisc, hquot, hsingle⟩,
      fun h => hdisc h.2.1⟩

/-- A residual seven-row helper is in exactly one of three
owner-Paid regimes: row owner not Paid, unpaid-row witness,
discounted, single iff holds; row owner Paid, quotient-unique,
not discounted, single iff holds; or row owner Paid, alien,
discounted, single iff fails. -/
theorem residual_ownerPaid_trichotomy
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (_residual : ResidualRow c w) :
    ((¬ RowOwnerPaid c w ∧
        CGWitnessSufficiency.UnpaidRow c w ∧ Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ (RowOwnerPaid c w ∧ QuotientUnique c ∧
        ¬ Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ (RowOwnerPaid c w ∧
        (∃ h, AlienWitnessOwner h c w) ∧ Discounted c ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w))) ∨
    (((RowOwnerPaid c w ∧ QuotientUnique c ∧
          ¬ Discounted c ∧
          (Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ (¬ RowOwnerPaid c w ∧
          CGWitnessSufficiency.UnpaidRow c w ∧ Discounted c ∧
          (Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ (RowOwnerPaid c w ∧
          (∃ h, AlienWitnessOwner h c w) ∧ Discounted c ∧
          ¬ (Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w)))) ∨
    ((RowOwnerPaid c w ∧
        (∃ h, AlienWitnessOwner h c w) ∧ Discounted c ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ (¬ RowOwnerPaid c w ∧
        CGWitnessSufficiency.UnpaidRow c w ∧ Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ (RowOwnerPaid c w ∧ QuotientUnique c ∧
        ¬ Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w))) := by
  by_cases hpaid : RowOwnerPaid c w
  · by_cases hdisc : Discounted c
    · have halien :=
        ((CGSevenRowOwnerPaid.discounted_and_rowOwnerPaid_iff_alien_and_not_unpaidRow
          hit).1 ⟨hdisc, hpaid⟩).1
      have hnotsingle :=
        ((CGSevenRowOwnerPaidObservable.rowOwnerPaid_and_discounted_iff
          hit).1 ⟨hpaid, hdisc⟩).2.2
      exact Or.inr (Or.inr ⟨⟨hpaid, halien, hdisc, hnotsingle⟩,
        fun h => h.1 hpaid,
        fun h => h.2.2.1 hdisc⟩)
    · have hquot :=
        ((CGSevenRowObservableTrichotomy.quotientUnique_regime_iff_not_discounted
          hit).2 hdisc).1
      have hsingle :=
        ((CGSevenRowOwnerPaidObservable.rowOwnerPaid_and_not_discounted_iff
          hit).1 ⟨hpaid, hdisc⟩).2.2
      exact Or.inr (Or.inl ⟨⟨hpaid, hquot, hdisc, hsingle⟩,
        fun h => h.1 hpaid,
        fun h => hdisc h.2.2.1⟩)
  · have hunpaid :=
      (CGSevenRowOwnerPaidLocation.not_rowOwnerPaid_iff_residual_and_unpaidRow.1
        hpaid).2
    have hobs :=
      (CGSevenRowOwnerPaidObservable.not_rowOwnerPaid_iff_discounted_and_single_iff
        hit).1 hpaid
    exact Or.inl ⟨⟨hpaid, hunpaid, hobs.1, hobs.2⟩,
      fun h => hpaid h.1,
      fun h => hpaid h.1⟩

/-- Every seven-row helper lies in one of five
location/owner-Paid regimes: collapsed quotient-unique,
collapsed alien, residual unpaid, residual Paid
quotient-unique, or residual Paid alien. -/
theorem sevenRow_ownerPaid_five_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧ RowOwnerPaid c w ∧
        ¬ Discounted c ∧ QuotientUnique c) ∨
    (CollapsedClass c w ∧ RowOwnerPaid c w ∧ Discounted c ∧
        (∃ h, AlienWitnessOwner h c w)) ∨
    (ResidualRow c w ∧ ¬ RowOwnerPaid c w ∧
        CGWitnessSufficiency.UnpaidRow c w ∧ Discounted c) ∨
    (ResidualRow c w ∧ RowOwnerPaid c w ∧
        QuotientUnique c ∧ ¬ Discounted c) ∨
    (ResidualRow c w ∧ RowOwnerPaid c w ∧
        (∃ h, AlienWitnessOwner h c w) ∧ Discounted c) := by
  rcases (CGResidualRowPartition.sevenRow_iff_collapsed_or_residual).1
      hit with collapsed | residual
  · rcases collapsed_ownerPaid_dichotomy collapsed with
      ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl ⟨collapsed, h.1, h.2.1, h.2.2.1⟩
    · exact Or.inr (Or.inl ⟨collapsed, h.1, h.2.1, h.2.2.1⟩)
  · rcases residual_ownerPaid_trichotomy hit residual with
      ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩
    · exact Or.inr (Or.inr (Or.inl
        ⟨residual, h.1, h.2.1, h.2.2.1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨residual, h.1, h.2.1, h.2.2.1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨residual, h.1, h.2.1, h.2.2.1⟩)))

#print axioms collapsed_ownerPaid_dichotomy
#print axioms residual_ownerPaid_trichotomy
#print axioms sevenRow_ownerPaid_five_regimes

end CollatzConjecture.CGSevenRowOwnerPaidFiveRegimes
