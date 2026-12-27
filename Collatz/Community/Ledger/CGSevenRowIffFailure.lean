import Collatz.Community.Ledger.CGResidualRowCharacterization

/-! Exact failure characterization of the second iff on the
seven rows, for the conditional discount test (notes
n-2d3dd0019b, n-43c0fecfba).  Every seven-row helper satisfies
`OwnOne`, so it is `Discounted` exactly when a witness-shaped
owner exists.  Hence a seven-row helper that is not `Discounted`
has no witness-shaped owner at all, so quotient uniqueness holds
vacuously there; contrapositively, failure of quotient uniqueness
on a seven-row helper forces `Discounted`, and therefore the
strict Batch price comparison.  Combining this with the landed
two iff statements under quotient uniqueness and with unpaid-row
sufficiency: on a seven-row helper, `Discounted` iff unpaid-row
witness holds exactly when quotient uniqueness holds or an
unpaid-row witness exists, and likewise for the strict price
comparison.  Its failure is exactly `Discounted` with no
unpaid-row witness and no quotient uniqueness.  Whether quotient
uniqueness holds, whether an unpaid-row witness is satisfiable,
the necessity projection over all 71 forms, and the unconditional
full two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowIffFailure
open Row314BatchPointed (Discounted weight)
open CGTerminalWitnessUnique (WitnessOwner)
open CGWitnessQuotientUnique (QuotientUnique)

/-- Every seven-row helper satisfies `OwnOne`. -/
theorem ownOne_of_sevenRow {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) :
    Row314OwnTwoLift.OwnOne c := by
  rcases hit with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ |
    ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ |
    ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · exact CGABOwnOneTwoIff.own_one_A t
  · exact CGABOwnOneTwoIff.own_one_B t
  · exact CGResidualArithmetic.own_one_C t
  · exact CGResidualArithmetic.own_one_D t
  · exact CGResidualArithmetic.own_one_E t
  · exact CGResidualArithmetic.own_one_F t
  · exact CGResidualArithmetic.own_one_G t

/-- A seven-row helper is `Discounted` exactly when a
witness-shaped owner exists. -/
theorem discounted_iff_exists_witnessOwner_of_sevenRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    Discounted c ↔ ∃ h, WitnessOwner h c :=
  ⟨fun disc =>
      (CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.1
        disc).2,
    fun ⟨h, hw⟩ =>
      CGWitnessOwnerRows.discounted_iff_ownOne_witnessOwner.2
        ⟨ownOne_of_sevenRow hit, h, hw⟩⟩

/-- A seven-row helper that is not `Discounted` has no
witness-shaped owner, so quotient uniqueness holds vacuously. -/
theorem quotientUnique_of_not_discounted_of_sevenRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (ndisc : ¬ Discounted c) : QuotientUnique c := by
  have none : ∀ h, ¬ WitnessOwner h c := fun h hw =>
    ndisc ((discounted_iff_exists_witnessOwner_of_sevenRow
      hit).2 ⟨h, hw⟩)
  exact ⟨fun h _ hw _ => absurd hw (none h),
    fun h _ hw _ => absurd hw (none h),
    fun h _ hw _ => absurd hw (none h),
    fun h _ hw _ => absurd hw (none h),
    fun h _ hw _ => absurd hw (none h),
    fun h _ hw _ => absurd hw (none h),
    fun h _ hw _ => absurd hw (none h)⟩

/-- Failure of quotient uniqueness on a seven-row helper forces
`Discounted`. -/
theorem discounted_of_not_quotientUnique_of_sevenRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (nquot : ¬ QuotientUnique c) : Discounted c := by
  by_contra ndisc
  exact nquot
    (quotientUnique_of_not_discounted_of_sevenRow hit ndisc)

/-- Failure of quotient uniqueness on a seven-row helper forces
the strict Batch price comparison. -/
theorem cheaper_of_not_quotientUnique_of_sevenRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (nquot : ¬ QuotientUnique c) :
    weight c < weight (CGRowArithmetic.buyer w) :=
  (CGSevenRowPriceIff.price_iff_of_sevenRow hit).2
    (discounted_of_not_quotientUnique_of_sevenRow hit nquot)

/-- On a seven-row helper, the second iff statement holds
exactly when quotient uniqueness holds or an unpaid-row witness
exists. -/
theorem discounted_iff_unpaidRow_iff_quotientUnique_or_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ↔
      QuotientUnique c ∨
        CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · intro hiff
    by_cases unpaid : CGWitnessSufficiency.UnpaidRow c w
    · exact Or.inr unpaid
    · refine Or.inl
        (quotientUnique_of_not_discounted_of_sevenRow hit ?_)
      exact fun disc => unpaid (hiff.1 disc)
  · rintro (quot | unpaid)
    · exact (CGWitnessQuotientUnique.two_iff_of_sevenRow_of_quotientUnique
        quot hit).2.1
    · exact ⟨fun _ => unpaid,
        fun _ => CGWitnessSufficiency.discounted_of_unpaidRow
          unpaid⟩

/-- On a seven-row helper, the strict price comparison iff
unpaid-row witness holds exactly when quotient uniqueness holds
or an unpaid-row witness exists. -/
theorem cheaper_iff_unpaidRow_iff_quotientUnique_or_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      QuotientUnique c ∨
        CGWitnessSufficiency.UnpaidRow c w := by
  have hprice := CGSevenRowPriceIff.price_iff_of_sevenRow hit
  constructor
  · intro hiff
    exact (discounted_iff_unpaidRow_iff_quotientUnique_or_unpaidRow
      hit).1 ⟨fun disc => hiff.1 (hprice.2 disc),
        fun unpaid => hprice.1 (hiff.2 unpaid)⟩
  · intro hor
    have hiff :=
      (discounted_iff_unpaidRow_iff_quotientUnique_or_unpaidRow
        hit).2 hor
    exact ⟨fun cheaper => hiff.1 (hprice.1 cheaper),
      fun unpaid => hprice.2 (hiff.2 unpaid)⟩

/-- Failure of the second iff statement on a seven-row helper is
exactly `Discounted` with no unpaid-row witness and no quotient
uniqueness. -/
theorem not_discounted_iff_unpaidRow_iff_failure
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ (Discounted c ↔
        CGWitnessSufficiency.UnpaidRow c w)) ↔
      Discounted c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ QuotientUnique c := by
  constructor
  · intro hfail
    have hor :=
      (discounted_iff_unpaidRow_iff_quotientUnique_or_unpaidRow
        hit).not.1 hfail
    push Not at hor
    refine ⟨?_, hor.2, hor.1⟩
    exact discounted_of_not_quotientUnique_of_sevenRow hit hor.1
  · rintro ⟨disc, nunpaid, -⟩ hiff
    exact nunpaid (hiff.1 disc)

#print axioms ownOne_of_sevenRow
#print axioms discounted_iff_exists_witnessOwner_of_sevenRow
#print axioms quotientUnique_of_not_discounted_of_sevenRow
#print axioms discounted_of_not_quotientUnique_of_sevenRow
#print axioms cheaper_of_not_quotientUnique_of_sevenRow
#print axioms discounted_iff_unpaidRow_iff_quotientUnique_or_unpaidRow
#print axioms cheaper_iff_unpaidRow_iff_quotientUnique_or_unpaidRow
#print axioms not_discounted_iff_unpaidRow_iff_failure

end CollatzConjecture.CGSevenRowIffFailure
