import Collatz.Community.Ledger.CGAlienWitnessOwner

/-! Alien-owner characterization of `Discounted` and of the
strict Batch price comparison on the seven rows, for the
conditional discount test (notes n-2d3dd0019b, n-43c0fecfba),
continuing `CGAlienWitnessOwner`.  An alien owner is in
particular a witness-shaped owner, and every seven-row helper
satisfies `OwnOne`, so an alien owner forces `Discounted` and
hence the strict price comparison.  Conversely, `Discounted`
with no unpaid-row witness is exactly failure of the second
iff statement, which `CGAlienWitnessOwner` shows is witnessed
by an alien owner.  Hence on a seven-row helper, `Discounted`
holds exactly when an unpaid-row witness or an alien owner
exists, likewise for the strict price comparison, and failure
of either iff statement is exactly an alien owner with no
unpaid-row witness.  In particular a seven-row helper that is
not `Discounted`, or at which quotient uniqueness holds, has
no alien owner.  Whether quotient uniqueness holds, whether an
unpaid-row or alien witness is satisfiable, the necessity
projection over all 71 forms, and the unconditional full two
iff statements remain open. -/
namespace CollatzConjecture.CGAlienWitnessCharacterization
open Row314BatchPointed (Discounted weight)
open CGTerminalWitnessUnique (WitnessOwner)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)

/-- An alien owner on a seven-row helper forces `Discounted`. -/
theorem discounted_of_alienWitnessOwner
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    {h : ℕ} (alien : AlienWitnessOwner h c w) :
    Discounted c :=
  (CGSevenRowIffFailure.discounted_iff_exists_witnessOwner_of_sevenRow
    hit).2 ⟨h, alien.1⟩

/-- An alien owner on a seven-row helper forces the strict
Batch price comparison. -/
theorem cheaper_of_alienWitnessOwner
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    {h : ℕ} (alien : AlienWitnessOwner h c w) :
    weight c < weight (CGRowArithmetic.buyer w) :=
  (CGSevenRowPriceIff.price_iff_of_sevenRow hit).2
    (discounted_of_alienWitnessOwner hit alien)

/-- On a seven-row helper, `Discounted` holds exactly when an
unpaid-row witness or an alien owner exists. -/
theorem discounted_iff_unpaidRow_or_alienWitnessOwner
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w ∨
      ∃ h, AlienWitnessOwner h c w := by
  constructor
  · intro disc
    by_cases unpaid : CGWitnessSufficiency.UnpaidRow c w
    · exact Or.inl unpaid
    · exact Or.inr
        (CGAlienWitnessOwner.exists_alienWitnessOwner_of_failure
          hit (fun hiff => unpaid (hiff.1 disc)))
  · rintro (unpaid | ⟨h, alien⟩)
    · exact CGWitnessSufficiency.discounted_of_unpaidRow unpaid
    · exact discounted_of_alienWitnessOwner hit alien

/-- On a seven-row helper, the strict Batch price comparison
holds exactly when an unpaid-row witness or an alien owner
exists. -/
theorem cheaper_iff_unpaidRow_or_alienWitnessOwner
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    weight c < weight (CGRowArithmetic.buyer w) ↔
      CGWitnessSufficiency.UnpaidRow c w ∨
        ∃ h, AlienWitnessOwner h c w :=
  (CGSevenRowPriceIff.price_iff_of_sevenRow hit).trans
    (discounted_iff_unpaidRow_or_alienWitnessOwner hit)

/-- Failure of the second iff statement on a seven-row helper
is exactly an alien owner with no unpaid-row witness. -/
theorem failure_iff_alienWitnessOwner_and_not_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ↔
      (∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · intro hfail
    refine ⟨CGAlienWitnessOwner.exists_alienWitnessOwner_of_failure
      hit hfail, ?_⟩
    intro unpaid
    exact hfail
      ⟨fun _ => unpaid,
        fun _ => CGWitnessSufficiency.discounted_of_unpaidRow
          unpaid⟩
  · rintro ⟨⟨h, alien⟩, nunpaid⟩ hiff
    exact nunpaid
      (hiff.1 (discounted_of_alienWitnessOwner hit alien))

/-- Failure of the price iff statement on a seven-row helper
is exactly an alien owner with no unpaid-row witness. -/
theorem cheaper_failure_iff_alienWitnessOwner_and_not_unpaidRow
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    ¬ (weight c < weight (CGRowArithmetic.buyer w) ↔
        CGWitnessSufficiency.UnpaidRow c w) ↔
      (∃ h, AlienWitnessOwner h c w) ∧
        ¬ CGWitnessSufficiency.UnpaidRow c w := by
  constructor
  · intro hfail
    refine ⟨CGAlienWitnessOwner.exists_alienWitnessOwner_of_cheaper_failure
      hit hfail, ?_⟩
    intro unpaid
    exact hfail
      ⟨fun _ => unpaid,
        fun _ => CGWitnessSufficiency.cheaper_of_unpaidRow
          unpaid⟩
  · rintro ⟨⟨h, alien⟩, nunpaid⟩ hiff
    exact nunpaid
      (hiff.1 (cheaper_of_alienWitnessOwner hit alien))

/-- A seven-row helper that is not `Discounted` has no alien
owner. -/
theorem not_alienWitnessOwner_of_not_discounted
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (ndisc : ¬ Discounted c) (h : ℕ) :
    ¬ AlienWitnessOwner h c w :=
  fun alien => ndisc (discounted_of_alienWitnessOwner hit alien)

/-- Quotient uniqueness at a seven-row helper excludes alien
owners there. -/
theorem not_alienWitnessOwner_of_quotientUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (quot : QuotientUnique c) (h : ℕ) :
    ¬ AlienWitnessOwner h c w :=
  fun alien =>
    CGAlienWitnessOwner.not_quotientUnique_of_alienWitnessOwner
      hit alien quot

#print axioms discounted_of_alienWitnessOwner
#print axioms cheaper_of_alienWitnessOwner
#print axioms discounted_iff_unpaidRow_or_alienWitnessOwner
#print axioms cheaper_iff_unpaidRow_or_alienWitnessOwner
#print axioms failure_iff_alienWitnessOwner_and_not_unpaidRow
#print axioms cheaper_failure_iff_alienWitnessOwner_and_not_unpaidRow
#print axioms not_alienWitnessOwner_of_not_discounted
#print axioms not_alienWitnessOwner_of_quotientUnique

end CollatzConjecture.CGAlienWitnessCharacterization
