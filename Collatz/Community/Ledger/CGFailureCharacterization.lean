import Collatz.Community.Ledger.CGSevenRowIffFailure

/-! Failure characterization for the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowIffFailure`.  Since an unpaid-row witness always gives
`Discounted`, the second iff statement on a seven-row helper is
equivalent to `¬ Discounted ∨ UnpaidRow`, and likewise for the
strict price comparison.  Failure of the price iff is exactly
failure of the discounted iff.  On a collapsed class, where the
unpaid-row witness is false outright, failure is equivalent to
`Discounted`, to strict cheapness, and to failure of quotient
uniqueness.  In general a failure lies in a collapsed class or in
an explicit residual case, has a witness-shaped owner, and every
matching row owner C-G is Paid at the original stock.  Whether
quotient uniqueness holds, whether an unpaid-row witness is
satisfiable, the necessity projection over all 71 forms, and the
unconditional full two iff statements remain open. -/
namespace CollatzConjecture.CGFailureCharacterization
open Row314BatchPointed (Discounted weight)
open CGTerminalWitnessUnique (WitnessOwner)
open CGWitnessQuotientUnique (QuotientUnique)
open CGCollapsedClassTwoIff (CollapsedClass)

/-- The second iff statement is `¬ Discounted ∨ UnpaidRow`. -/
theorem discounted_iff_unpaidRow_iff_not_discounted_or_unpaidRow
    {c w : ℕ} :
    (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ↔
      ¬ Discounted c ∨ CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · intro hiff
    by_cases disc : Discounted c
    · exact Or.inr (hiff.1 disc)
    · exact Or.inl disc
  · rintro (ndisc | unpaid)
    · exact ⟨fun disc => absurd disc ndisc,
        fun unpaid =>
          absurd (CGWitnessSufficiency.discounted_of_unpaidRow
            unpaid) ndisc⟩
    · exact ⟨fun _ => unpaid,
        fun _ => CGWitnessSufficiency.discounted_of_unpaidRow
          unpaid⟩

/-- The price iff statement is `¬ cheaper ∨ UnpaidRow` on a
seven-row helper. -/
theorem cheaper_iff_unpaidRow_iff_not_cheaper_or_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      ¬ weight c < weight (CGRowArithmetic.buyer w) ∨
        CGWitnessSufficiency.UnpaidRow c w := by
  have hprice := CGSevenRowPriceIff.price_iff_of_sevenRow hit
  constructor
  · intro hiff
    by_cases cheaper :
        weight c < weight (CGRowArithmetic.buyer w)
    · exact Or.inr (hiff.1 cheaper)
    · exact Or.inl cheaper
  · rintro (ncheaper | unpaid)
    · exact ⟨fun cheaper => absurd cheaper ncheaper,
        fun unpaid => absurd
          (hprice.2 (CGWitnessSufficiency.discounted_of_unpaidRow
            unpaid)) ncheaper⟩
    · exact ⟨fun _ => unpaid,
        fun _ => hprice.2
          (CGWitnessSufficiency.discounted_of_unpaidRow unpaid)⟩

/-- Failure of the price iff is exactly failure of the
discounted iff, in the explicit form of
`CGSevenRowIffFailure`. -/
theorem not_cheaper_iff_unpaidRow_iff_failure
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      Discounted c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c := by
  have hprice := CGSevenRowPriceIff.price_iff_of_sevenRow hit
  constructor
  · intro hfail
    apply (CGSevenRowIffFailure.not_discounted_iff_unpaidRow_iff_failure
      hit).1
    intro hiff
    apply hfail
    exact ⟨fun cheaper => hiff.1 (hprice.1 cheaper),
      fun unpaid => hprice.2 (hiff.2 unpaid)⟩
  · intro hfail hiff
    exact (CGSevenRowIffFailure.not_discounted_iff_unpaidRow_iff_failure
      hit).2 hfail
      ⟨fun disc => hiff.1 (hprice.2 disc),
        fun unpaid => hprice.1 (hiff.2 unpaid)⟩

/-- On a collapsed class, failure of the second iff is exactly
`Discounted`. -/
theorem failure_of_collapsedClass_iff_discounted
    {c w : ℕ} (collapsed : CollapsedClass c w) :
    (¬ (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      Discounted c := by
  have hit := CGCollapsedClassTwoIff.sevenRow_of_collapsedClass
    collapsed
  constructor
  · intro hfail
    exact ((CGSevenRowIffFailure.not_discounted_iff_unpaidRow_iff_failure
      hit).1 hfail).1
  · intro disc hiff
    exact CGCollapsedClassTwoIff.not_unpaidRow_of_collapsedClass
      collapsed (hiff.1 disc)

/-- On a collapsed class, failure of the second iff is exactly
strict cheapness. -/
theorem failure_of_collapsedClass_iff_cheaper
    {c w : ℕ} (collapsed : CollapsedClass c w) :
    (¬ (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      weight c < weight (CGRowArithmetic.buyer w) := by
  have hit := CGCollapsedClassTwoIff.sevenRow_of_collapsedClass
    collapsed
  exact (failure_of_collapsedClass_iff_discounted
    collapsed).trans
    (CGSevenRowPriceIff.price_iff_of_sevenRow hit).symm

/-- On a collapsed class, failure of the second iff is exactly
failure of quotient uniqueness. -/
theorem failure_of_collapsedClass_iff_not_quotientUnique
    {c w : ℕ} (collapsed : CollapsedClass c w) :
    (¬ (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      ¬ QuotientUnique c := by
  constructor
  · intro hfail
    have hit :=
      CGCollapsedClassTwoIff.sevenRow_of_collapsedClass collapsed
    exact ((CGSevenRowIffFailure.not_discounted_iff_unpaidRow_iff_failure
      hit).1 hfail).2.2
  · intro nquot
    apply (failure_of_collapsedClass_iff_discounted
      collapsed).2
    by_contra ndisc
    exact nquot
      ((CGCollapsedClassTwoIff.quotientUnique_iff_not_discounted_of_collapsedClass
        collapsed).2 ndisc)

/-- A failure on a seven-row helper lies in a collapsed class or
in an explicit residual case. -/
theorem collapsed_or_residualCases_of_failure
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hfail : ¬ (Discounted c ↔
      CGWitnessSufficiency.UnpaidRow c w)) :
    CollapsedClass c w ∨
      CGResidualRowCharacterization.ResidualCases c w := by
  rcases (CGResidualRowPartition.sevenRow_iff_collapsed_or_residual.1
      hit) with collapsed | residual
  · exact Or.inl collapsed
  · exact Or.inr
      (CGResidualRowCharacterization.residual_iff_cases.1 residual)

/-- A failure on a seven-row helper has a witness-shaped
owner. -/
theorem exists_witnessOwner_of_failure
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hfail : ¬ (Discounted c ↔
      CGWitnessSufficiency.UnpaidRow c w)) :
    ∃ h, WitnessOwner h c :=
  (CGSevenRowIffFailure.discounted_iff_exists_witnessOwner_of_sevenRow
    hit).1
    (((CGSevenRowIffFailure.not_discounted_iff_unpaidRow_iff_failure
      hit).1 hfail).1)

/-- If there is no unpaid-row witness at row C, its owner is
Paid at the original stock. -/
theorem paid_C_of_not_unpaidRow (t : ℕ)
    (nunpaid : ¬ CGWitnessSufficiency.UnpaidRow
      (CGRowArithmetic.cC t) (CGRowArithmetic.wC t)) :
    Row314CommonRank.Paid CGWitnessSufficiency.stock
      (CGWholeClassMergers.hC t) := by
  by_contra hpaid
  exact nunpaid (Or.inl ⟨t, rfl, rfl, hpaid⟩)

/-- If there is no unpaid-row witness at row D, its owner is
Paid at the original stock. -/
theorem paid_D_of_not_unpaidRow (t : ℕ)
    (nunpaid : ¬ CGWitnessSufficiency.UnpaidRow
      (CGRowArithmetic.cD t) (CGRowArithmetic.wD t)) :
    Row314CommonRank.Paid CGWitnessSufficiency.stock
      (CGWholeClassMergers.hD t) := by
  by_contra hpaid
  exact nunpaid (Or.inr (Or.inl ⟨t, rfl, rfl, hpaid⟩))

/-- If there is no unpaid-row witness at row E, its owner is
Paid at the original stock. -/
theorem paid_E_of_not_unpaidRow (t : ℕ)
    (nunpaid : ¬ CGWitnessSufficiency.UnpaidRow
      (CGRowArithmetic.cE t) (CGRowArithmetic.wE t)) :
    Row314CommonRank.Paid CGWitnessSufficiency.stock
      (CGWholeClassMergers.hE t) := by
  by_contra hpaid
  exact nunpaid (Or.inr (Or.inr (Or.inl ⟨t, rfl, rfl, hpaid⟩)))

/-- If there is no unpaid-row witness at row F, its owner is
Paid at the original stock. -/
theorem paid_F_of_not_unpaidRow (t : ℕ)
    (nunpaid : ¬ CGWitnessSufficiency.UnpaidRow
      (CGRowArithmetic.cF t) (CGRowArithmetic.wF t)) :
    Row314CommonRank.Paid CGWitnessSufficiency.stock
      (CGWholeClassMergers.hF t) := by
  by_contra hpaid
  exact nunpaid
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl, rfl, hpaid⟩))))

/-- If there is no unpaid-row witness at row G, its owner is
Paid at the original stock. -/
theorem paid_G_of_not_unpaidRow (t : ℕ)
    (nunpaid : ¬ CGWitnessSufficiency.UnpaidRow
      (CGRowArithmetic.cG t) (CGRowArithmetic.wG t)) :
    Row314CommonRank.Paid CGWitnessSufficiency.stock
      (CGWholeClassMergers.hG t) := by
  by_contra hpaid
  exact nunpaid
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, rfl, rfl, hpaid⟩))))

#print axioms discounted_iff_unpaidRow_iff_not_discounted_or_unpaidRow
#print axioms cheaper_iff_unpaidRow_iff_not_cheaper_or_unpaidRow
#print axioms not_cheaper_iff_unpaidRow_iff_failure
#print axioms failure_of_collapsedClass_iff_discounted
#print axioms failure_of_collapsedClass_iff_not_quotientUnique
#print axioms collapsed_or_residualCases_of_failure
#print axioms exists_witnessOwner_of_failure
#print axioms paid_C_of_not_unpaidRow
#print axioms paid_G_of_not_unpaidRow

end CollatzConjecture.CGFailureCharacterization
