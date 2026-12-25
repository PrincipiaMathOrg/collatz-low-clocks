import Collatz.Community.Ledger.CGSevenRowObservableTrichotomy

/-! Row-owner Paid status for the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowObservableTrichotomy`.  `RowOwnerPaid c w` says every
row owner matching `(c, w)` is Paid at the original stock.  This
holds exactly when there is no unpaid-row witness: rows A/B are
always Paid, and on rows C-G Paid of the matching owner is the
negation of the unpaid-row existential.  Consequently, on a
seven-row helper, `Discounted` (equivalently strict cheapness)
together with row-owner Paid is exactly the alien regime: proving
the matching row owner Paid does not by itself exclude a discount,
which can still come from an alien owner.  The observable
trichotomy therefore reads: unpaid-row with row owner not Paid;
quotient-unique with row owner Paid and no discount; or alien
with row owner Paid and a discount.  Whether quotient uniqueness
holds, whether an unpaid-row or alien witness is satisfiable, the
necessity projection over all 71 forms, and the unconditional
full two iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowOwnerPaid
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)

/-- Every row owner matching `(c, w)` is Paid at the original
stock. -/
def RowOwnerPaid (c w : ℕ) : Prop :=
  (∀ t, c = CGSixRowPriceIff.cA t → w = CGSixRowPriceIff.wA t →
    Row314CommonRank.Paid CGWitnessSufficiency.stock
      (ABWholeClassMergers.hA t)) ∧
  (∀ t, c = CGSixRowPriceIff.cB t → w = CGSixRowPriceIff.wB t →
    Row314CommonRank.Paid CGWitnessSufficiency.stock
      (ABWholeClassMergers.hB t)) ∧
  (∀ t, c = CGRowArithmetic.cC t → w = CGRowArithmetic.wC t →
    Row314CommonRank.Paid CGWitnessSufficiency.stock
      (CGWholeClassMergers.hC t)) ∧
  (∀ t, c = CGRowArithmetic.cD t → w = CGRowArithmetic.wD t →
    Row314CommonRank.Paid CGWitnessSufficiency.stock
      (CGWholeClassMergers.hD t)) ∧
  (∀ t, c = CGRowArithmetic.cE t → w = CGRowArithmetic.wE t →
    Row314CommonRank.Paid CGWitnessSufficiency.stock
      (CGWholeClassMergers.hE t)) ∧
  (∀ t, c = CGRowArithmetic.cF t → w = CGRowArithmetic.wF t →
    Row314CommonRank.Paid CGWitnessSufficiency.stock
      (CGWholeClassMergers.hF t)) ∧
  (∀ t, c = CGRowArithmetic.cG t → w = CGRowArithmetic.wG t →
    Row314CommonRank.Paid CGWitnessSufficiency.stock
      (CGWholeClassMergers.hG t))

/-- Row-owner Paid holds exactly when there is no unpaid-row
witness. -/
theorem rowOwnerPaid_iff_not_unpaidRow {c w : ℕ} :
    RowOwnerPaid c w ↔
      ¬ CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · intro paid unpaid
    rcases unpaid with ⟨t, rfl, rfl, notpaid⟩ |
      ⟨t, rfl, rfl, notpaid⟩ | ⟨t, rfl, rfl, notpaid⟩ |
      ⟨t, rfl, rfl, notpaid⟩ | ⟨t, rfl, rfl, notpaid⟩
    · exact notpaid (paid.2.2.1 t rfl rfl)
    · exact notpaid (paid.2.2.2.1 t rfl rfl)
    · exact notpaid (paid.2.2.2.2.1 t rfl rfl)
    · exact notpaid (paid.2.2.2.2.2.1 t rfl rfl)
    · exact notpaid (paid.2.2.2.2.2.2 t rfl rfl)
  · intro nunpaid
    refine ⟨fun t _ _ => CGSixRowPriceIff.paid_A_stock t,
      fun t _ _ => CGSixRowPriceIff.paid_B_stock t,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro t hc hw
      subst hc
      subst hw
      exact CGFailureCharacterization.paid_C_of_not_unpaidRow
        t nunpaid
    · intro t hc hw
      subst hc
      subst hw
      exact CGFailureCharacterization.paid_D_of_not_unpaidRow
        t nunpaid
    · intro t hc hw
      subst hc
      subst hw
      exact CGFailureCharacterization.paid_E_of_not_unpaidRow
        t nunpaid
    · intro t hc hw
      subst hc
      subst hw
      exact CGFailureCharacterization.paid_F_of_not_unpaidRow
        t nunpaid
    · intro t hc hw
      subst hc
      subst hw
      exact CGFailureCharacterization.paid_G_of_not_unpaidRow
        t nunpaid

/-- On a seven-row helper, Discounted together with row-owner
Paid is exactly the alien regime. -/
theorem discounted_and_rowOwnerPaid_iff_alien_and_not_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (Discounted c ∧ RowOwnerPaid c w) ↔
      ((∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · rintro ⟨disc, paid⟩
    have nunpaid : ¬ CGWitnessSufficiency.UnpaidRow c w :=
      rowOwnerPaid_iff_not_unpaidRow.1 paid
    exact ⟨((CGAlienWitnessCharacterization.discounted_iff_unpaidRow_or_alienWitnessOwner
      hit).1 disc).resolve_left nunpaid, nunpaid⟩
  · rintro ⟨⟨h, alien⟩, nunpaid⟩
    exact ⟨CGAlienWitnessCharacterization.discounted_of_alienWitnessOwner
        hit alien,
      rowOwnerPaid_iff_not_unpaidRow.2 nunpaid⟩

/-- On a seven-row helper, strict cheapness together with
row-owner Paid is exactly the alien regime. -/
theorem cheaper_and_rowOwnerPaid_iff_alien_and_not_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ∧
        RowOwnerPaid c w) ↔
      ((∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) := by
  constructor
  · rintro ⟨cheaper, paid⟩
    exact (discounted_and_rowOwnerPaid_iff_alien_and_not_unpaidRow
      hit).1
      ⟨(CGSevenRowPriceIff.price_iff_of_sevenRow hit).1 cheaper,
        paid⟩
  · intro halien
    have hdisc :=
      (discounted_and_rowOwnerPaid_iff_alien_and_not_unpaidRow
        hit).2 halien
    exact ⟨(CGSevenRowPriceIff.price_iff_of_sevenRow hit).2
        hdisc.1, hdisc.2⟩

/-- Observable trichotomy with row-owner Paid status: exactly
one of unpaid-row with row owner not Paid, quotient-unique with
row owner Paid and no discount, or alien with row owner Paid
and a discount. -/
theorem observable_paid_trichotomy
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ((CGWitnessSufficiency.UnpaidRow c w ∧
        ¬ RowOwnerPaid c w ∧ Discounted c ∧
        weight c < weight (CGRowArithmetic.buyer w)) ∧
      ¬ (QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) ∧
      ¬ ((∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w)) ∨
    (((QuotientUnique c ∧
          ¬ CGWitnessSufficiency.UnpaidRow c w) ∧
        RowOwnerPaid c w ∧ ¬ Discounted c ∧
        ¬ weight c < weight (CGRowArithmetic.buyer w)) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ ((∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w)) ∨
    ((((∃ h, AlienWitnessOwner h c w) ∧
          ¬ CGWitnessSufficiency.UnpaidRow c w) ∧
        RowOwnerPaid c w ∧ Discounted c ∧
        weight c < weight (CGRowArithmetic.buyer w)) ∧
      ¬ CGWitnessSufficiency.UnpaidRow c w ∧
      ¬ (QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w)) := by
  rcases CGSevenRowRegimeClassification.regime_trichotomy hit with
    ⟨hunpaid, hnotquot, hnotalien⟩ |
    ⟨hquot, hnotunpaid, hnotalien⟩ |
    ⟨halien, hnotunpaid, hnotquot⟩
  · exact Or.inl ⟨⟨hunpaid,
      fun paid => rowOwnerPaid_iff_not_unpaidRow.1 paid hunpaid,
      CGWitnessSufficiency.discounted_of_unpaidRow hunpaid,
      CGWitnessSufficiency.cheaper_of_unpaidRow hunpaid⟩,
      hnotquot, hnotalien⟩
  · have hcons :=
      CGSevenRowRegimeConsequences.quotientUnique_regime_consequences
        hit hquot.1 hquot.2
    exact Or.inr (Or.inl ⟨⟨hquot,
      rowOwnerPaid_iff_not_unpaidRow.2 hnotunpaid,
      hcons.1, hcons.2.1⟩, hnotunpaid, hnotalien⟩)
  · have hcons :=
      CGSevenRowRegimeConsequences.alien_regime_consequences
        hit halien.1 halien.2
    exact Or.inr (Or.inr ⟨⟨halien,
      rowOwnerPaid_iff_not_unpaidRow.2 hnotunpaid,
      hcons.1, hcons.2.1⟩, hnotunpaid, hnotquot⟩)

#print axioms rowOwnerPaid_iff_not_unpaidRow
#print axioms discounted_and_rowOwnerPaid_iff_alien_and_not_unpaidRow
#print axioms cheaper_and_rowOwnerPaid_iff_alien_and_not_unpaidRow
#print axioms observable_paid_trichotomy

end CollatzConjecture.CGSevenRowOwnerPaid
