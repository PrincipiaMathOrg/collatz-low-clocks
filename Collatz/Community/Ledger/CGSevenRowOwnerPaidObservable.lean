import Collatz.Community.Ledger.CGSevenRowOwnerPaidLocation

/-! Observable owner-Paid criteria for the conditional
discount test (notes n-2d3dd0019b, n-43c0fecfba),
continuing `CGSevenRowOwnerPaidLocation`.  Failure of
row-owner Paid is exactly a discounted (equivalently
strictly cheaper) helper for which the discounted
single iff statement holds.  With row owner Paid, no
discount is exactly no cheapness with the single iff
holding, and a discount is exactly cheapness with the
single iff failing.  Hence exactly one of three
observable owner-Paid regimes holds.  Whether quotient
uniqueness holds, whether an unpaid-row or alien
witness is satisfiable, the necessity projection over
all 71 forms, and the unconditional full two iff
statements remain open. -/
namespace CollatzConjecture.CGSevenRowOwnerPaidObservable
open Row314BatchPointed (Discounted weight)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)

/-- Failure of row-owner Paid is exactly a discounted
helper for which the discounted single iff holds. -/
theorem not_rowOwnerPaid_iff_discounted_and_single_iff
    {c w : ℕ} (_hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ RowOwnerPaid c w ↔
      Discounted c ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · intro hnot
    have hunpaid : CGWitnessSufficiency.UnpaidRow c w := by
      by_contra h
      exact hnot
        (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.2 h)
    exact ⟨CGWitnessSufficiency.discounted_of_unpaidRow hunpaid,
      ⟨fun _ => hunpaid,
        fun _ =>
          CGWitnessSufficiency.discounted_of_unpaidRow hunpaid⟩⟩
  · rintro ⟨hdisc, hsingle⟩ hpaid
    have hunpaid := hsingle.1 hdisc
    exact CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
      hpaid hunpaid

/-- Failure of row-owner Paid is exactly a strictly
cheaper helper for which the discounted single iff
holds. -/
theorem not_rowOwnerPaid_iff_cheaper_and_single_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ RowOwnerPaid c w ↔
      weight c < weight (CGRowArithmetic.buyer w) ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) := by
  have hcheap :=
    CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit
  rw [not_rowOwnerPaid_iff_discounted_and_single_iff hit]
  constructor
  · rintro ⟨hdisc, hsingle⟩
    exact ⟨hcheap.1 hdisc, hsingle⟩
  · rintro ⟨hcheaper, hsingle⟩
    exact ⟨hcheap.2 hcheaper, hsingle⟩

/-- With row owner Paid, no discount is exactly no
cheapness with the discounted single iff holding. -/
theorem rowOwnerPaid_and_not_discounted_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (RowOwnerPaid c w ∧ ¬ Discounted c) ↔
      (RowOwnerPaid c w ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) := by
  have hcheap :=
    CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit
  constructor
  · rintro ⟨hpaid, hnotdisc⟩
    have hnotunpaid :
        ¬ CGWitnessSufficiency.UnpaidRow c w :=
      CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        hpaid
    exact ⟨hpaid, fun h => hnotdisc (hcheap.2 h),
      ⟨fun h => absurd h hnotdisc,
        fun h => absurd h hnotunpaid⟩⟩
  · rintro ⟨hpaid, hnotcheaper, -⟩
    exact ⟨hpaid, fun h => hnotcheaper (hcheap.1 h)⟩

/-- With row owner Paid, a discount is exactly
cheapness with the discounted single iff failing. -/
theorem rowOwnerPaid_and_discounted_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (RowOwnerPaid c w ∧ Discounted c) ↔
      (RowOwnerPaid c w ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) := by
  have hcheap :=
    CGSevenRowRegimeTruthTable.discounted_iff_cheaper hit
  constructor
  · rintro ⟨hpaid, hdisc⟩
    have hnotunpaid :
        ¬ CGWitnessSufficiency.UnpaidRow c w :=
      CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        hpaid
    exact ⟨hpaid, hcheap.1 hdisc,
      fun hsingle => hnotunpaid (hsingle.1 hdisc)⟩
  · rintro ⟨hpaid, hcheaper, -⟩
    exact ⟨hpaid, hcheap.2 hcheaper⟩

/-- Exactly one observable owner-Paid regime holds on a
seven-row helper: row owner not Paid, residual,
discounted, cheaper, single iff holds; row owner Paid,
not discounted, not cheaper, single iff holds,
collapsed or residual; or row owner Paid, discounted,
cheaper, single iff fails, collapsed or residual. -/
theorem ownerPaid_observable_trichotomy
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((¬ RowOwnerPaid c w ∧ ResidualRow c w ∧
        Discounted c ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w)) ∧
      ¬ (RowOwnerPaid c w ∧ ¬ Discounted c ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
        (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (CollapsedClass c w ∨ ResidualRow c w)) ∧
      ¬ (RowOwnerPaid c w ∧ Discounted c ∧
        weight c < weight (CGRowArithmetic.buyer w) ∧
        ¬ (Discounted c ↔
          CGWitnessSufficiency.UnpaidRow c w) ∧
        (CollapsedClass c w ∨ ResidualRow c w))) ∨
    (((RowOwnerPaid c w ∧ ¬ Discounted c ∧
          ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
          (Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (CollapsedClass c w ∨ ResidualRow c w)) ∧
        ¬ (¬ RowOwnerPaid c w ∧ ResidualRow c w ∧
          Discounted c ∧
          weight c < weight (CGRowArithmetic.buyer w) ∧
          (Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ (RowOwnerPaid c w ∧ Discounted c ∧
          weight c < weight (CGRowArithmetic.buyer w) ∧
          ¬ (Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (CollapsedClass c w ∨ ResidualRow c w)))) ∨
    ((RowOwnerPaid c w ∧ Discounted c ∧
          weight c < weight (CGRowArithmetic.buyer w) ∧
          ¬ (Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (CollapsedClass c w ∨ ResidualRow c w)) ∧
        ¬ (¬ RowOwnerPaid c w ∧ ResidualRow c w ∧
          Discounted c ∧
          weight c < weight (CGRowArithmetic.buyer w) ∧
          (Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w)) ∧
        ¬ (RowOwnerPaid c w ∧ ¬ Discounted c ∧
          ¬ weight c < weight (CGRowArithmetic.buyer w) ∧
          (Discounted c ↔
            CGWitnessSufficiency.UnpaidRow c w) ∧
          (CollapsedClass c w ∨ ResidualRow c w))) := by
  have hloc :=
    (CGResidualRowPartition.sevenRow_iff_collapsed_or_residual).1
      hit
  by_cases hpaid : RowOwnerPaid c w
  · by_cases hdisc : Discounted c
    · have hobs :=
        (rowOwnerPaid_and_discounted_iff hit).1 ⟨hpaid, hdisc⟩
      exact Or.inr (Or.inr ⟨⟨hobs.1, hdisc, hobs.2.1,
        hobs.2.2, hloc⟩,
        fun h => h.1 hpaid,
        fun h => h.2.1 hdisc⟩)
    · have hobs :=
        (rowOwnerPaid_and_not_discounted_iff hit).1
          ⟨hpaid, hdisc⟩
      exact Or.inr (Or.inl ⟨⟨hobs.1, hdisc, hobs.2.1,
        hobs.2.2, hloc⟩,
        fun h => h.1 hpaid,
        fun h => hdisc h.2.1⟩)
  · have hobs :=
      (not_rowOwnerPaid_iff_discounted_and_single_iff hit).1
        hpaid
    have hresidual : ResidualRow c w :=
      (CGSevenRowOwnerPaidLocation.not_rowOwnerPaid_iff_residual_and_unpaidRow.1
        hpaid).1
    have hcheaper :
        weight c < weight (CGRowArithmetic.buyer w) :=
      ((not_rowOwnerPaid_iff_cheaper_and_single_iff hit).1
        hpaid).1
    exact Or.inl ⟨⟨hpaid, hresidual, hobs.1, hcheaper,
      hobs.2⟩,
      fun h => hpaid h.1,
      fun h => hpaid h.1⟩

#print axioms not_rowOwnerPaid_iff_discounted_and_single_iff
#print axioms not_rowOwnerPaid_iff_cheaper_and_single_iff
#print axioms rowOwnerPaid_and_not_discounted_iff
#print axioms rowOwnerPaid_and_discounted_iff
#print axioms ownerPaid_observable_trichotomy
end CollatzConjecture.CGSevenRowOwnerPaidObservable
