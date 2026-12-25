import Collatz.Community.Ledger.CGFailureCharacterization

/-! Alien witness owners for the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGFailureCharacterization`.  Failure of the second iff
statement on a seven-row helper is `Discounted` with no
unpaid-row witness, and `Discounted` supplies a witness-shaped
owner `h`.  That owner cannot be the matching row owner: on
rows A/B the row owner is Paid at the original stock while a
witness-shaped (Residual) owner is not, and on rows C-G
equality would itself be an unpaid-row witness.  Since both
owners are `7` mod `8`, their `h / 8` quotients also differ.
So a failure is always witnessed by an alien owner, and an
alien owner on a seven-row helper refutes `QuotientUnique`.
Whether quotient uniqueness holds, whether an unpaid-row
witness is satisfiable, the necessity projection over all 71
forms, and the unconditional full two iff statements remain
open. -/
namespace CollatzConjecture.CGAlienWitnessOwner
open Row314BatchPointed (Discounted weight)
open CGTerminalWitnessUnique (WitnessOwner)
open CGWitnessQuotientUnique (QuotientUnique)

/-- A witness-shaped owner that is not Paid at the original
stock and differs, in value and in `h / 8` quotient, from every
row owner matching `(c, w)`. -/
def AlienWitnessOwner (h c w : ℕ) : Prop :=
  WitnessOwner h c ∧
    ¬ Row314CommonRank.Paid CGWitnessSufficiency.stock h ∧
    (∀ t, c = CGSixRowPriceIff.cA t →
      h ≠ ABWholeClassMergers.hA t ∧
        h / 8 ≠ ABWholeClassMergers.hA t / 8) ∧
    (∀ t, c = CGSixRowPriceIff.cB t →
      h ≠ ABWholeClassMergers.hB t ∧
        h / 8 ≠ ABWholeClassMergers.hB t / 8) ∧
    (∀ t, c = CGRowArithmetic.cC t → w = CGRowArithmetic.wC t →
      h ≠ CGWholeClassMergers.hC t ∧
        h / 8 ≠ CGWholeClassMergers.hC t / 8) ∧
    (∀ t, c = CGRowArithmetic.cD t → w = CGRowArithmetic.wD t →
      h ≠ CGWholeClassMergers.hD t ∧
        h / 8 ≠ CGWholeClassMergers.hD t / 8) ∧
    (∀ t, c = CGRowArithmetic.cE t → w = CGRowArithmetic.wE t →
      h ≠ CGWholeClassMergers.hE t ∧
        h / 8 ≠ CGWholeClassMergers.hE t / 8) ∧
    (∀ t, c = CGRowArithmetic.cF t → w = CGRowArithmetic.wF t →
      h ≠ CGWholeClassMergers.hF t ∧
        h / 8 ≠ CGWholeClassMergers.hF t / 8) ∧
    (∀ t, c = CGRowArithmetic.cG t → w = CGRowArithmetic.wG t →
      h ≠ CGWholeClassMergers.hG t ∧
        h / 8 ≠ CGWholeClassMergers.hG t / 8)

/-- Failure of the second iff on a seven-row helper is
witnessed by an alien owner. -/
theorem exists_alienWitnessOwner_of_failure
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hfail : ¬ (Discounted c ↔
      CGWitnessSufficiency.UnpaidRow c w)) :
    ∃ h, AlienWitnessOwner h c w := by
  obtain ⟨h, hw⟩ :=
    CGFailureCharacterization.exists_witnessOwner_of_failure
      hit hfail
  have nunpaid : ¬ CGWitnessSufficiency.UnpaidRow c w :=
    ((CGSevenRowIffFailure.not_discounted_iff_unpaidRow_iff_failure
      hit).1 hfail).2.1
  have hnotpaid : ¬ Row314CommonRank.Paid
      CGWitnessSufficiency.stock h :=
    CGSevenRowWitness.not_paid_of_residual hw.2.1
  refine ⟨h, hw, hnotpaid, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t hc
    constructor
    · intro heq
      subst heq
      rw [hc] at hw
      exact CGWitnessOwnerRows.not_witnessOwner_A t hw
    · intro hdiv
      have heq : h = ABWholeClassMergers.hA t :=
        CGWitnessPickUnique.eq_of_mod_eight_div_eq hw.2.2.1
          (CGTerminalPredAll.hA_mod_eight t) hdiv
      subst heq
      rw [hc] at hw
      exact CGWitnessOwnerRows.not_witnessOwner_A t hw
  · intro t hc
    constructor
    · intro heq
      subst heq
      rw [hc] at hw
      exact CGWitnessOwnerRows.not_witnessOwner_B t hw
    · intro hdiv
      have heq : h = ABWholeClassMergers.hB t :=
        CGWitnessPickUnique.eq_of_mod_eight_div_eq hw.2.2.1
          (CGTerminalPredAll.hB_mod_eight t) hdiv
      subst heq
      rw [hc] at hw
      exact CGWitnessOwnerRows.not_witnessOwner_B t hw
  · intro t hc hw'
    constructor
    · intro heq
      exact nunpaid (Or.inl ⟨t, hc, hw', by
        rw [← heq]; exact hnotpaid⟩)
    · intro hdiv
      have heq : h = CGWholeClassMergers.hC t :=
        CGWitnessPickUnique.eq_of_mod_eight_div_eq hw.2.2.1
          (CGRowArithmetic.row_C t).2.2.2.1 hdiv
      exact nunpaid (Or.inl ⟨t, hc, hw', by
        rw [← heq]; exact hnotpaid⟩)
  · intro t hc hw'
    constructor
    · intro heq
      exact nunpaid (Or.inr (Or.inl ⟨t, hc, hw', by
        rw [← heq]; exact hnotpaid⟩))
    · intro hdiv
      have heq : h = CGWholeClassMergers.hD t :=
        CGWitnessPickUnique.eq_of_mod_eight_div_eq hw.2.2.1
          (CGRowArithmetic.row_D t).2.2.2.1 hdiv
      exact nunpaid (Or.inr (Or.inl ⟨t, hc, hw', by
        rw [← heq]; exact hnotpaid⟩))
  · intro t hc hw'
    constructor
    · intro heq
      exact nunpaid (Or.inr (Or.inr (Or.inl ⟨t, hc, hw', by
        rw [← heq]; exact hnotpaid⟩)))
    · intro hdiv
      have heq : h = CGWholeClassMergers.hE t :=
        CGWitnessPickUnique.eq_of_mod_eight_div_eq hw.2.2.1
          (CGRowArithmetic.row_E t).2.2.2.1 hdiv
      exact nunpaid (Or.inr (Or.inr (Or.inl ⟨t, hc, hw', by
        rw [← heq]; exact hnotpaid⟩)))
  · intro t hc hw'
    constructor
    · intro heq
      exact nunpaid
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, hc, hw', by
          rw [← heq]; exact hnotpaid⟩))))
    · intro hdiv
      have heq : h = CGWholeClassMergers.hF t :=
        CGWitnessPickUnique.eq_of_mod_eight_div_eq hw.2.2.1
          (CGRowArithmetic.row_F t).2.2.2.1 hdiv
      exact nunpaid
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, hc, hw', by
          rw [← heq]; exact hnotpaid⟩))))
  · intro t hc hw'
    constructor
    · intro heq
      exact nunpaid
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, hc, hw', by
          rw [← heq]; exact hnotpaid⟩))))
    · intro hdiv
      have heq : h = CGWholeClassMergers.hG t :=
        CGWitnessPickUnique.eq_of_mod_eight_div_eq hw.2.2.1
          (CGRowArithmetic.row_G t).2.2.2.1 hdiv
      exact nunpaid
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, hc, hw', by
          rw [← heq]; exact hnotpaid⟩))))

/-- Failure of the price iff on a seven-row helper is also
witnessed by an alien owner. -/
theorem exists_alienWitnessOwner_of_cheaper_failure
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (hfail : ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
      CGWitnessSufficiency.UnpaidRow c w)) :
    ∃ h, AlienWitnessOwner h c w :=
  exists_alienWitnessOwner_of_failure hit
    ((CGSevenRowIffFailure.not_discounted_iff_unpaidRow_iff_failure
      hit).2
      ((CGFailureCharacterization.not_cheaper_iff_unpaidRow_iff_failure
        hit).1 hfail))

/-- An alien owner on a seven-row helper refutes quotient
uniqueness at that helper. -/
theorem not_quotientUnique_of_alienWitnessOwner
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    {h : ℕ} (alien : AlienWitnessOwner h c w) :
    ¬ QuotientUnique c := by
  intro quot
  rcases hit with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ |
    ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ |
    ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · exact (alien.2.2.1 t rfl).2 (quot.1 h t alien.1 rfl)
  · exact (alien.2.2.2.1 t rfl).2 (quot.2.1 h t alien.1 rfl)
  · exact (alien.2.2.2.2.1 t rfl rfl).2
      (quot.2.2.1 h t alien.1 rfl)
  · exact (alien.2.2.2.2.2.1 t rfl rfl).2
      (quot.2.2.2.1 h t alien.1 rfl)
  · exact (alien.2.2.2.2.2.2.1 t rfl rfl).2
      (quot.2.2.2.2.1 h t alien.1 rfl)
  · exact (alien.2.2.2.2.2.2.2.1 t rfl rfl).2
      (quot.2.2.2.2.2.1 h t alien.1 rfl)
  · exact (alien.2.2.2.2.2.2.2.2 t rfl rfl).2
      (quot.2.2.2.2.2.2 h t alien.1 rfl)

#print axioms exists_alienWitnessOwner_of_failure
#print axioms exists_alienWitnessOwner_of_cheaper_failure
#print axioms not_quotientUnique_of_alienWitnessOwner

end CollatzConjecture.CGAlienWitnessOwner
