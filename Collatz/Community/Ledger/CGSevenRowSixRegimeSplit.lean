import Collatz.Community.Ledger.CGSevenRowFiveRegimeOwnerPaidTwoIffSignatureRecovery
import Collatz.Community.Ledger.CGSevenRowFiveRegimeQuotientRecovery

/-! Six-regime split of the conditional discount
test (notes n-2d3dd0019b, n-43c0fecfba),
continuing
`CGSevenRowFiveRegimeOwnerPaidTwoIffSignatureRecovery`
and `CGSevenRowFiveRegimeQuotientRecovery`.
The residual unpaid regime, the one named regime
that did not fix quotient uniqueness, is split
according as quotient uniqueness holds or an alien
witness owner exists.  On a seven-row helper
exactly one of the resulting six regimes holds;
quotient uniqueness is exactly the three quotient
regimes, an alien witness owner exists exactly in
the three alien regimes, discounting is exactly
the four discounted regimes, and an unpaid-row
witness is exactly one of the two residual unpaid
subregimes.  Whether quotient uniqueness holds,
whether an unpaid-row or alien witness is
satisfiable, the necessity projection over all 71
forms, and the unconditional full two iff
statements remain open. -/
namespace CollatzConjecture.CGSevenRowSixRegimeSplit
open Row314BatchPointed (Discounted)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualUnpaidRegime ResidualQuotientRegime
   ResidualAlienRegime)

/-- Residual unpaid regime with quotient
uniqueness (hence no alien witness owner). -/
abbrev ResidualUnpaidQuotientRegime (c w : ℕ) : Prop :=
  ResidualUnpaidRegime c w ∧ QuotientUnique c

/-- Residual unpaid regime with an alien witness
owner (hence without quotient uniqueness). -/
abbrev ResidualUnpaidAlienRegime (c w : ℕ) : Prop :=
  ResidualUnpaidRegime c w ∧
    ∃ h, AlienWitnessOwner h c w

/-- The residual unpaid regime splits into exactly
one of its quotient and alien subregimes. -/
theorem residualUnpaid_split
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (h : ResidualUnpaidRegime c w) :
    (ResidualUnpaidQuotientRegime c w ∧
      ¬ ResidualUnpaidAlienRegime c w) ∨
    (ResidualUnpaidAlienRegime c w ∧
      ¬ ResidualUnpaidQuotientRegime c w) := by
  by_cases hquot : QuotientUnique c
  · exact Or.inl ⟨⟨h, hquot⟩, fun g =>
      (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
        hit).1 hquot g.2⟩
  · exact Or.inr ⟨⟨h,
      (CGAlienWitnessUniqueIff.exists_alienWitnessOwner_iff_not_quotientUnique
        hit).2 hquot⟩,
      fun g => hquot g.2⟩

/-- Exactly one of the six regimes holds on a
seven-row helper. -/
theorem six_regimes_exactly_one
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedQuotientRegime c w ∧
      ¬ CollapsedAlienRegime c w ∧
      ¬ ResidualUnpaidQuotientRegime c w ∧
      ¬ ResidualUnpaidAlienRegime c w ∧
      ¬ ResidualQuotientRegime c w ∧
      ¬ ResidualAlienRegime c w) ∨
    (CollapsedAlienRegime c w ∧
      ¬ CollapsedQuotientRegime c w ∧
      ¬ ResidualUnpaidQuotientRegime c w ∧
      ¬ ResidualUnpaidAlienRegime c w ∧
      ¬ ResidualQuotientRegime c w ∧
      ¬ ResidualAlienRegime c w) ∨
    (ResidualUnpaidQuotientRegime c w ∧
      ¬ CollapsedQuotientRegime c w ∧
      ¬ CollapsedAlienRegime c w ∧
      ¬ ResidualUnpaidAlienRegime c w ∧
      ¬ ResidualQuotientRegime c w ∧
      ¬ ResidualAlienRegime c w) ∨
    (ResidualUnpaidAlienRegime c w ∧
      ¬ CollapsedQuotientRegime c w ∧
      ¬ CollapsedAlienRegime c w ∧
      ¬ ResidualUnpaidQuotientRegime c w ∧
      ¬ ResidualQuotientRegime c w ∧
      ¬ ResidualAlienRegime c w) ∨
    (ResidualQuotientRegime c w ∧
      ¬ CollapsedQuotientRegime c w ∧
      ¬ CollapsedAlienRegime c w ∧
      ¬ ResidualUnpaidQuotientRegime c w ∧
      ¬ ResidualUnpaidAlienRegime c w ∧
      ¬ ResidualAlienRegime c w) ∨
    (ResidualAlienRegime c w ∧
      ¬ CollapsedQuotientRegime c w ∧
      ¬ CollapsedAlienRegime c w ∧
      ¬ ResidualUnpaidQuotientRegime c w ∧
      ¬ ResidualUnpaidAlienRegime c w ∧
      ¬ ResidualQuotientRegime c w) := by
  rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
      hit with h | h | h | h | h
  · exact Or.inl ⟨h.1, h.2.1,
      fun g => h.2.2.1 g.1, fun g => h.2.2.1 g.1,
      h.2.2.2.1, h.2.2.2.2⟩
  · exact Or.inr (Or.inl ⟨h.1, h.2.1,
      fun g => h.2.2.1 g.1, fun g => h.2.2.1 g.1,
      h.2.2.2.1, h.2.2.2.2⟩)
  · rcases residualUnpaid_split hit h.1 with g | g
    · exact Or.inr (Or.inr (Or.inl ⟨g.1, h.2.1,
        h.2.2.1, g.2, h.2.2.2.1, h.2.2.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g.1, h.2.1,
        h.2.2.1, g.2, h.2.2.2.1, h.2.2.2.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,
      h.2.1, h.2.2.1,
      fun g => h.2.2.2.1 g.1, fun g => h.2.2.2.1 g.1,
      h.2.2.2.2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1,
      h.2.1, h.2.2.1,
      fun g => h.2.2.2.1 g.1, fun g => h.2.2.2.1 g.1,
      h.2.2.2.2⟩))))

/-- Quotient uniqueness is exactly one of the
three quotient regimes. -/
theorem quotientUnique_iff_six_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    QuotientUnique c ↔
      CollapsedQuotientRegime c w ∨
        ResidualUnpaidQuotientRegime c w ∨
        ResidualQuotientRegime c w := by
  constructor
  · intro hquot
    rcases (CGSevenRowFiveRegimeQuotientRecovery.quotientUnique_iff_regimes
        hit).1 hquot with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rintro (h | h | h)
    · exact h.2.2.2
    · exact h.2
    · exact h.2.2.1

/-- An alien witness owner exists exactly in one
of the three alien regimes. -/
theorem exists_alienWitnessOwner_iff_six_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (∃ h, AlienWitnessOwner h c w) ↔
      CollapsedAlienRegime c w ∨
        ResidualUnpaidAlienRegime c w ∨
        ResidualAlienRegime c w := by
  constructor
  · intro halien
    rcases (CGSevenRowFiveRegimeQuotientRecovery.exists_alienWitnessOwner_iff_regimes
        hit).1 halien with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rintro (h | h | h)
    · exact h.2.2.2
    · exact h.2
    · exact h.2.2.1

/-- Failure of quotient uniqueness is exactly one
of the three alien regimes. -/
theorem not_quotientUnique_iff_six_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ QuotientUnique c) ↔
      CollapsedAlienRegime c w ∨
        ResidualUnpaidAlienRegime c w ∨
        ResidualAlienRegime c w := by
  have halien :
      (∃ h, AlienWitnessOwner h c w) ↔
        ¬ QuotientUnique c :=
    CGAlienWitnessUniqueIff.exists_alienWitnessOwner_iff_not_quotientUnique
      hit
  exact halien.symm.trans
    (exists_alienWitnessOwner_iff_six_regimes hit)

/-- Discounting is exactly one of the four
discounted regimes. -/
theorem discounted_iff_six_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    Discounted c ↔
      CollapsedAlienRegime c w ∨
        ResidualUnpaidQuotientRegime c w ∨
        ResidualUnpaidAlienRegime c w ∨
        ResidualAlienRegime c w := by
  constructor
  · intro hdisc
    rcases six_regimes_exactly_one hit with
      h | h | h | h | h | h
    · exact absurd hdisc h.1.2.2.1
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact absurd hdisc h.1.2.2.2
    · exact Or.inr (Or.inr (Or.inr h.1))
  · rintro (h | h | h | h)
    · exact h.2.2.1
    · exact h.1.2.2.2
    · exact h.1.2.2.2
    · exact h.2.2.2

/-- No discount is exactly one of the two
undiscounted quotient regimes. -/
theorem not_discounted_iff_six_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ Discounted c) ↔
      CollapsedQuotientRegime c w ∨
        ResidualQuotientRegime c w := by
  constructor
  · intro hnotdisc
    rcases six_regimes_exactly_one hit with
      h | h | h | h | h | h
    · exact Or.inl h.1
    · exact absurd h.1.2.2.1 hnotdisc
    · exact absurd h.1.1.2.2.2 hnotdisc
    · exact absurd h.1.1.2.2.2 hnotdisc
    · exact Or.inr h.1
    · exact absurd h.1.2.2.2 hnotdisc
  · rintro (h | h)
    · exact h.2.2.1
    · exact h.2.2.2

/-- An unpaid-row witness is exactly one of the
two residual unpaid subregimes. -/
theorem unpaidRow_iff_six_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    CGWitnessSufficiency.UnpaidRow c w ↔
      ResidualUnpaidQuotientRegime c w ∨
        ResidualUnpaidAlienRegime c w := by
  constructor
  · intro hunpaid
    rcases six_regimes_exactly_one hit with
      h | h | h | h | h | h
    · exact absurd hunpaid
        (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
          h.1.2.1)
    · exact absurd hunpaid
        (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
          h.1.2.1)
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact absurd hunpaid
        (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
          h.1.2.1)
    · exact absurd hunpaid
        (CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
          h.1.2.1)
  · rintro (h | h)
    · exact h.1.2.2.1
    · exact h.1.2.2.1

/-- Row-owner Paid is exactly one of the four
regimes other than the residual unpaid
subregimes. -/
theorem rowOwnerPaid_iff_six_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    RowOwnerPaid c w ↔
      CollapsedQuotientRegime c w ∨
        CollapsedAlienRegime c w ∨
        ResidualQuotientRegime c w ∨
        ResidualAlienRegime c w := by
  constructor
  · intro hpaid
    rcases six_regimes_exactly_one hit with
      h | h | h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact absurd hpaid h.1.1.2.1
    · exact absurd hpaid h.1.1.2.1
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
  · rintro (h | h | h | h)
    · exact h.2.1
    · exact h.2.1
    · exact h.2.1
    · exact h.2.1

#print axioms residualUnpaid_split
#print axioms six_regimes_exactly_one
#print axioms quotientUnique_iff_six_regimes
#print axioms exists_alienWitnessOwner_iff_six_regimes
#print axioms not_quotientUnique_iff_six_regimes
#print axioms discounted_iff_six_regimes
#print axioms not_discounted_iff_six_regimes
#print axioms unpaidRow_iff_six_regimes
#print axioms rowOwnerPaid_iff_six_regimes

end CollatzConjecture.CGSevenRowSixRegimeSplit
