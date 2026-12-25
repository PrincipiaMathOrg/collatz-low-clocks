import Collatz.Community.Ledger.CGSevenRowFiveRegimeSingleIffRecovery

/-! Quotient-uniqueness recovery for the five named
regimes of the conditional discount test (notes
n-2d3dd0019b, n-43c0fecfba), continuing
`CGSevenRowFiveRegimeSingleIffRecovery`.  On a
seven-row helper quotient uniqueness is exactly a
quotient regime or the residual unpaid regime with
quotient uniqueness; failure of quotient uniqueness
(equivalently an alien witness owner) is exactly an
alien regime or the residual unpaid regime without
quotient uniqueness.  Collapsed location together
with quotient uniqueness or its failure recovers the
collapsed quotient or collapsed alien regime, and
residual location with quotient uniqueness and no
unpaid-row witness, respectively an alien witness
and row-owner Paid, recovers the residual quotient
or residual alien regime.  Whether quotient
uniqueness holds, whether an unpaid-row or alien
witness is satisfiable, the necessity projection
over all 71 forms, and the unconditional full two
iff statements remain open. -/
namespace CollatzConjecture.CGSevenRowFiveRegimeQuotientRecovery
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)
open CGSevenRowOwnerPaid (RowOwnerPaid)
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)
open CGSevenRowOwnerPaidFiveRegimeDecision
  (CollapsedQuotientRegime CollapsedAlienRegime
   ResidualUnpaidRegime ResidualQuotientRegime
   ResidualAlienRegime)

/-- Quotient uniqueness is exactly a quotient regime,
or the residual unpaid regime with quotient
uniqueness. -/
theorem quotientUnique_iff_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    QuotientUnique c ↔
      CollapsedQuotientRegime c w ∨
        ResidualQuotientRegime c w ∨
        (ResidualUnpaidRegime c w ∧
          QuotientUnique c) := by
  constructor
  · intro hquot
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact Or.inl h.1
    · exact absurd h.1.2.2.2
        ((CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
          hit).1 hquot)
    · exact Or.inr (Or.inr ⟨h.1, hquot⟩)
    · exact Or.inr (Or.inl h.1)
    · exact absurd h.1.2.2.1
        ((CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
          hit).1 hquot)
  · rintro (h | h | h)
    · exact h.2.2.2
    · exact h.2.2.1
    · exact h.2

/-- Failure of quotient uniqueness is exactly an
alien regime, or the residual unpaid regime without
quotient uniqueness. -/
theorem not_quotientUnique_iff_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ QuotientUnique c) ↔
      CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w ∨
        (ResidualUnpaidRegime c w ∧
          ¬ QuotientUnique c) := by
  constructor
  · intro hnotquot
    rcases CGSevenRowOwnerPaidFiveRegimeDecision.five_regimes_exactly_one
        hit with h | h | h | h | h
    · exact absurd h.1.2.2.2 hnotquot
    · exact Or.inl h.1
    · exact Or.inr (Or.inr ⟨h.1, hnotquot⟩)
    · exact absurd h.1.2.2.1 hnotquot
    · exact Or.inr (Or.inl h.1)
  · rintro (h | h | h)
    · exact fun hquot =>
        (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
          hit).1 hquot h.2.2.2
    · exact fun hquot =>
        (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
          hit).1 hquot h.2.2.1
    · exact h.2

/-- An alien witness owner exists exactly in an alien
regime, or in the residual unpaid regime with an
alien witness owner. -/
theorem exists_alienWitnessOwner_iff_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (∃ h, AlienWitnessOwner h c w) ↔
      CollapsedAlienRegime c w ∨
        ResidualAlienRegime c w ∨
        (ResidualUnpaidRegime c w ∧
          ∃ h, AlienWitnessOwner h c w) := by
  have halien :
      (∃ h, AlienWitnessOwner h c w) ↔
        ¬ QuotientUnique c :=
    CGAlienWitnessUniqueIff.exists_alienWitnessOwner_iff_not_quotientUnique
      hit
  constructor
  · intro hex
    rcases (not_quotientUnique_iff_regimes hit).1
        (halien.1 hex) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h.1, hex⟩)
  · rintro (h | h | h)
    · exact h.2.2.2
    · exact h.2.2.1
    · exact h.2

/-- No alien witness owner is exactly a quotient
regime, or the residual unpaid regime with no alien
witness owner. -/
theorem not_exists_alienWitnessOwner_iff_regimes
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (¬ ∃ h, AlienWitnessOwner h c w) ↔
      CollapsedQuotientRegime c w ∨
        ResidualQuotientRegime c w ∨
        (ResidualUnpaidRegime c w ∧
          ¬ ∃ h, AlienWitnessOwner h c w) := by
  have hquot :
      QuotientUnique c ↔
        ¬ ∃ h, AlienWitnessOwner h c w :=
    CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
      hit
  constructor
  · intro hnone
    rcases (quotientUnique_iff_regimes hit).1
        (hquot.2 hnone) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h.1, hnone⟩)
  · rintro (h | h | h)
    · exact hquot.1 h.2.2.2
    · exact hquot.1 h.2.2.1
    · exact h.2

/-- Collapsed location with quotient uniqueness is
exactly the collapsed quotient regime. -/
theorem collapsed_and_quotientUnique_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧ QuotientUnique c) ↔
      CollapsedQuotientRegime c w := by
  constructor
  · rintro ⟨hcoll, hquot⟩
    rcases (quotientUnique_iff_regimes hit).1 hquot with
      h | h | h
    · exact h
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll h.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll h.1.1).elim
  · intro h
    exact ⟨h.1, h.2.2.2⟩

/-- Collapsed location without quotient uniqueness is
exactly the collapsed alien regime. -/
theorem collapsed_and_not_quotientUnique_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (CollapsedClass c w ∧ ¬ QuotientUnique c) ↔
      CollapsedAlienRegime c w := by
  constructor
  · rintro ⟨hcoll, hnotquot⟩
    rcases (not_quotientUnique_iff_regimes hit).1
        hnotquot with h | h | h
    · exact h
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll h.1).elim
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        hcoll h.1.1).elim
  · intro h
    refine ⟨h.1, ?_⟩
    exact fun hquot =>
      (CGAlienWitnessUniqueIff.quotientUnique_iff_not_exists_alienWitnessOwner
        hit).1 hquot h.2.2.2

/-- Residual location with quotient uniqueness and no
unpaid-row witness is exactly the residual quotient
regime. -/
theorem residual_and_quotientUnique_and_not_unpaidRow_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (ResidualRow c w ∧ QuotientUnique c ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w) ↔
      ResidualQuotientRegime c w := by
  constructor
  · rintro ⟨hres, hquot, hnotunpaid⟩
    rcases (quotientUnique_iff_regimes hit).1 hquot with
      h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h.1 hres).elim
    · exact h
    · exact absurd h.1.2.2.1 hnotunpaid
  · intro h
    exact ⟨h.1, h.2.2.1,
      CGSevenRowOwnerPaid.rowOwnerPaid_iff_not_unpaidRow.1
        h.2.1⟩

/-- Residual location with an alien witness owner and
row-owner Paid is exactly the residual alien
regime. -/
theorem residual_and_alien_and_rowOwnerPaid_iff
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (ResidualRow c w ∧
        (∃ h, AlienWitnessOwner h c w) ∧
        RowOwnerPaid c w) ↔
      ResidualAlienRegime c w := by
  constructor
  · rintro ⟨hres, halien, hpaid⟩
    rcases (exists_alienWitnessOwner_iff_regimes hit).1
        halien with h | h | h
    · exact (CGResidualRowPartition.not_collapsed_and_residual
        h.1 hres).elim
    · exact h
    · exact absurd hpaid h.1.2.1
  · intro h
    exact ⟨h.1, h.2.2.1, h.2.1⟩

#print axioms quotientUnique_iff_regimes
#print axioms not_quotientUnique_iff_regimes
#print axioms exists_alienWitnessOwner_iff_regimes
#print axioms not_exists_alienWitnessOwner_iff_regimes
#print axioms collapsed_and_quotientUnique_iff
#print axioms collapsed_and_not_quotientUnique_iff
#print axioms residual_and_quotientUnique_and_not_unpaidRow_iff
#print axioms residual_and_alien_and_rowOwnerPaid_iff

end CollatzConjecture.CGSevenRowFiveRegimeQuotientRecovery
