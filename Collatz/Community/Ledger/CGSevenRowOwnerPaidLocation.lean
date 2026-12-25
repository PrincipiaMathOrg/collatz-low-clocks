import Collatz.Community.Ledger.CGSevenRowOwnerPaidAlienFailure

/-! Owner-Paid status by collapsed/residual location for the
conditional discount test (notes n-2d3dd0019b, n-43c0fecfba),
continuing `CGSevenRowOwnerPaidAlienFailure`.  A collapsed
helper always has its matching row owner Paid, so on the
collapsed class a discount (equivalently strict cheapness) is
exactly an alien witness owner, and no discount is exactly
quotient uniqueness.  Failure of row-owner Paid is exactly a
residual unpaid-row witness.  A residual helper with row owner
Paid is in exactly one of the quotient-unique/no-discount or
alien/discount regimes, while a residual helper whose row
owner is not Paid is unpaid, discounted and cheaper.  Hence
exactly one of three owner-Paid location regimes holds.
Whether quotient uniqueness holds, whether an unpaid-row or
alien witness is satisfiable, the necessity projection over
all 71 forms, and the unconditional full two iff statements
remain open. -/
namespace CollatzConjecture.CGSevenRowOwnerPaidLocation
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGAlienWitnessOwner (AlienWitnessOwner)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)

/-- A collapsed helper always has its matching row owner
Paid at the original stock. -/
theorem rowOwnerPaid_of_collapsedClass
    {c w : ℕ} (collapsed : CollapsedClass c w) :
    RowOwnerPaid c w :=
  CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.2
    (CGCollapsedClassTwoIff.not_unpaidRow_of_collapsedClass
      collapsed)

/-- Failure of row-owner Paid is exactly a residual
unpaid-row witness. -/
theorem not_rowOwnerPaid_iff_residual_and_unpaidRow
    {c w : ℕ} :
    ¬ RowOwnerPaid c w ↔
      ResidualRow c w ∧
        CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · intro hnot
    have hunpaid : CGWitnessSufficiency.UnpaidRow c w := by
      by_contra h
      exact hnot
        (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.2 h)
    exact ⟨CGResidualRowPartition.residual_of_unpaidRow
      hunpaid, hunpaid⟩
  · rintro ⟨-, hunpaid⟩ hpaid
    exact CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
      hpaid hunpaid

/-- On the collapsed class, Discounted is exactly an alien
witness owner with no unpaid-row witness. -/
theorem collapsed_and_discounted_iff_alien
    {c w : ℕ} :
    (CollapsedClass c w ∧ Discounted c) ↔
      (CollapsedClass c w ∧
        ((∃ h, AlienWitnessOwner h c w) ∧
          ¬ CGWitnessSufficiency.UnpaidRow c w)) := by
  constructor
  · rintro ⟨collapsed, hdisc⟩
    have hit :=
      CGCollapsedClassTwoIff.sevenRow_of_collapsedClass
        collapsed
    exact ⟨collapsed,
      (CGSevenRowOwnerPaid.discounted_and_rowOwnerPaid_iff_alien_and_not_unpaidRow
        hit).1 ⟨hdisc,
          rowOwnerPaid_of_collapsedClass collapsed⟩⟩
  · rintro ⟨collapsed, halien⟩
    have hit :=
      CGCollapsedClassTwoIff.sevenRow_of_collapsedClass
        collapsed
    exact ⟨collapsed,
      ((CGSevenRowOwnerPaid.discounted_and_rowOwnerPaid_iff_alien_and_not_unpaidRow
        hit).2 halien).1⟩

/-- On the collapsed class, strict cheapness is exactly an
alien witness owner with no unpaid-row witness. -/
theorem collapsed_and_cheaper_iff_alien
    {c w : ℕ} :
    (CollapsedClass c w ∧
        weight c < weight (CGRowArithmetic.buyer w)) ↔
      (CollapsedClass c w ∧
        ((∃ h, AlienWitnessOwner h c w) ∧
          ¬ CGWitnessSufficiency.UnpaidRow c w)) := by
  constructor
  · rintro ⟨collapsed, hcheaper⟩
    have hit :=
      CGCollapsedClassTwoIff.sevenRow_of_collapsedClass
        collapsed
    exact ⟨collapsed,
      (CGSevenRowOwnerPaid.cheaper_and_rowOwnerPaid_iff_alien_and_not_unpaidRow
        hit).1 ⟨hcheaper,
          rowOwnerPaid_of_collapsedClass collapsed⟩⟩
  · rintro ⟨collapsed, halien⟩
    have hit :=
      CGCollapsedClassTwoIff.sevenRow_of_collapsedClass
        collapsed
    exact ⟨collapsed,
      ((CGSevenRowOwnerPaid.cheaper_and_rowOwnerPaid_iff_alien_and_not_unpaidRow
        hit).2 halien).1⟩

/-- On the collapsed class, no discount is exactly quotient
uniqueness with no unpaid-row witness. -/
theorem collapsed_and_not_discounted_iff_quotientUnique
    {c w : ℕ} :
    (CollapsedClass c w ∧ ¬ Discounted c) ↔
      (CollapsedClass c w ∧ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · rintro ⟨collapsed, hnotdisc⟩
    have hit :=
      CGCollapsedClassTwoIff.sevenRow_of_collapsedClass
        collapsed
    have hquot :=
      (CGSevenRowObservableTrichotomy.quotientUnique_regime_iff_not_discounted
        hit).2 hnotdisc
    exact ⟨collapsed, hquot.1, hquot.2⟩
  · rintro ⟨collapsed, hquot, hnotunpaid⟩
    have hit :=
      CGCollapsedClassTwoIff.sevenRow_of_collapsedClass
        collapsed
    exact ⟨collapsed,
      (CGSevenRowObservableTrichotomy.quotientUnique_regime_iff_not_discounted
        hit).1 ⟨hquot, hnotunpaid⟩⟩

/-- A residual helper with row owner Paid is in exactly one
of the quotient-unique/no-discount or alien/discount
regimes. -/
theorem residual_and_rowOwnerPaid_regime
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (_hresidual : ResidualRow c w)
    (hpaid : RowOwnerPaid c w) :
    ((QuotientUnique c ∧ ¬ Discounted c) ∧
        ¬ ((∃ h, AlienWitnessOwner h c w) ∧ Discounted c)) ∨
      (((∃ h, AlienWitnessOwner h c w) ∧ Discounted c) ∧
        ¬ (QuotientUnique c ∧ ¬ Discounted c)) := by
  have hnotunpaid : ¬ CGWitnessSufficiency.UnpaidRow c w :=
    CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1 hpaid
  by_cases hdisc : Discounted c
  · have halien :=
      ((CGSevenRowOwnerPaid.discounted_and_rowOwnerPaid_iff_alien_and_not_unpaidRow
        hit).1 ⟨hdisc, hpaid⟩).1
    exact Or.inr ⟨⟨halien, hdisc⟩,
      fun h => h.2 hdisc⟩
  · have hquot :=
      ((CGSevenRowObservableTrichotomy.quotientUnique_regime_iff_not_discounted
        hit).2 hdisc).1
    exact Or.inl ⟨⟨hquot, hdisc⟩,
      fun h => hdisc h.2⟩

/-- A residual helper whose row owner is not Paid is unpaid,
discounted and cheaper. -/
theorem residual_and_not_rowOwnerPaid_consequences
    {c w : ℕ} (_hresidual : ResidualRow c w)
    (hnotpaid : ¬ RowOwnerPaid c w) :
    CGWitnessSufficiency.UnpaidRow c w ∧ Discounted c ∧
      weight c < weight (CGRowArithmetic.buyer w) := by
  have hunpaid :=
    (not_rowOwnerPaid_iff_residual_and_unpaidRow.1
      hnotpaid).2
  exact ⟨hunpaid,
    CGWitnessSufficiency.discounted_of_unpaidRow hunpaid,
    CGWitnessSufficiency.cheaper_of_unpaidRow hunpaid⟩

/-- Exactly one owner-Paid location regime holds on a
seven-row helper: row owner not Paid, residual and
discounted; row owner Paid, not discounted, collapsed or
residual; or row owner Paid, discounted, collapsed or
residual. -/
theorem ownerPaid_location_trichotomy
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((¬ RowOwnerPaid c w ∧ ResidualRow c w ∧
        Discounted c) ∧
      ¬ (RowOwnerPaid c w ∧ ¬ Discounted c ∧
        (CollapsedClass c w ∨ ResidualRow c w)) ∧
      ¬ (RowOwnerPaid c w ∧ Discounted c ∧
        (CollapsedClass c w ∨ ResidualRow c w))) ∨
    (((RowOwnerPaid c w ∧ ¬ Discounted c ∧
          (CollapsedClass c w ∨ ResidualRow c w)) ∧
        ¬ (¬ RowOwnerPaid c w ∧ ResidualRow c w ∧
          Discounted c) ∧
        ¬ (RowOwnerPaid c w ∧ Discounted c ∧
          (CollapsedClass c w ∨ ResidualRow c w)))) ∨
    ((RowOwnerPaid c w ∧ Discounted c ∧
          (CollapsedClass c w ∨ ResidualRow c w)) ∧
        ¬ (¬ RowOwnerPaid c w ∧ ResidualRow c w ∧
          Discounted c) ∧
        ¬ (RowOwnerPaid c w ∧ ¬ Discounted c ∧
          (CollapsedClass c w ∨ ResidualRow c w))) := by
  have hloc :=
    (CGResidualRowPartition.sevenRow_iff_collapsed_or_residual).1
      hit
  by_cases hpaid : RowOwnerPaid c w
  · by_cases hdisc : Discounted c
    · exact Or.inr (Or.inr ⟨⟨hpaid, hdisc, hloc⟩,
        fun h => h.1 hpaid, fun h => h.2.1 hdisc⟩)
    · exact Or.inr (Or.inl ⟨⟨hpaid, hdisc, hloc⟩,
        fun h => h.1 hpaid, fun h => hdisc h.2.1⟩)
  · have hresidual :=
      (not_rowOwnerPaid_iff_residual_and_unpaidRow.1
        hpaid).1
    have hunpaid :=
      (not_rowOwnerPaid_iff_residual_and_unpaidRow.1
        hpaid).2
    have hdisc :=
      CGWitnessSufficiency.discounted_of_unpaidRow hunpaid
    exact Or.inl ⟨⟨hpaid, hresidual, hdisc⟩,
      fun h => hpaid h.1, fun h => hpaid h.1⟩

#print axioms rowOwnerPaid_of_collapsedClass
#print axioms not_rowOwnerPaid_iff_residual_and_unpaidRow
#print axioms collapsed_and_discounted_iff_alien
#print axioms collapsed_and_cheaper_iff_alien
#print axioms collapsed_and_not_discounted_iff_quotientUnique
#print axioms residual_and_rowOwnerPaid_regime
#print axioms residual_and_not_rowOwnerPaid_consequences
#print axioms ownerPaid_location_trichotomy

end CollatzConjecture.CGSevenRowOwnerPaidLocation
