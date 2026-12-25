import Collatz.Community.Ledger.CGTerminalPredAll

/-! Witness-shaped terminal-owner uniqueness for the conditional
discount test (notes n-2d3dd0019b, n-43c0fecfba).
`CGTerminalOwnerUnique7.TerminalOwnerUnique7` quantifies over every
owner `h` with `h % 8 = 7` and `terminal h c`, but the owner that
actually arises from `Discounted c`
(`CGSevenRowWitness.discounted_witness`) satisfies more: `Guard h`,
`Residual h`, and the stock bound
`stock (parent h) ≤ stock c`. The hypothesis
`WitnessOwnerUnique` below restricts uniqueness to owners with
exactly those witness properties, so it is implied by
`TerminalOwnerUnique7` and is the weakest form of the hypothesis
that the necessity argument uses. Under it, Discounted on a
seven-row helper forces an unpaid C-G witness, and both restricted
iff statements hold. Whether `WitnessOwnerUnique` itself holds,
the necessity projection over all 71 forms, and the full two iff
statements remain open; no claim that an unpaid-row witness is
satisfiable. -/
namespace CollatzConjecture.CGTerminalWitnessUnique
open Row314BatchPointed (Discounted weight)

/-- The properties of the owner supplied by a Discounted witness. -/
def WitnessOwner (h c : ℕ) : Prop :=
  Row314CommonRank.Guard h ∧ Row314BatchPointed.Residual h ∧
    h % 8 = 7 ∧ Row314CostedPointed.terminal h c ∧
    CGWitnessSufficiency.stock (Row314CommonRank.parent h) ≤
      CGWitnessSufficiency.stock c

/-- Uniqueness restricted to witness-shaped owners: such an owner
of a seven-row helper equals the matching row owner. -/
def WitnessOwnerUnique (c : ℕ) : Prop :=
  (∀ h t, WitnessOwner h c → c = CGSixRowPriceIff.cA t →
    h = ABWholeClassMergers.hA t) ∧
  (∀ h t, WitnessOwner h c → c = CGSixRowPriceIff.cB t →
    h = ABWholeClassMergers.hB t) ∧
  (∀ h t, WitnessOwner h c → c = CGRowArithmetic.cC t →
    h = CGWholeClassMergers.hC t) ∧
  (∀ h t, WitnessOwner h c → c = CGRowArithmetic.cD t →
    h = CGWholeClassMergers.hD t) ∧
  (∀ h t, WitnessOwner h c → c = CGRowArithmetic.cE t →
    h = CGWholeClassMergers.hE t) ∧
  (∀ h t, WitnessOwner h c → c = CGRowArithmetic.cF t →
    h = CGWholeClassMergers.hF t) ∧
  (∀ h t, WitnessOwner h c → c = CGRowArithmetic.cG t →
    h = CGWholeClassMergers.hG t)

/-- The earlier `% 8 = 7` uniqueness hypothesis implies the
witness-shaped one: the latter is weaker. -/
theorem witnessOwnerUnique_of_unique7 {c : ℕ}
    (uniq : CGTerminalOwnerUnique7.TerminalOwnerUnique7 c) :
    WitnessOwnerUnique c :=
  ⟨fun h t hw => uniq.1 h t hw.2.2.1 hw.2.2.2.1,
    fun h t hw => uniq.2.1 h t hw.2.2.1 hw.2.2.2.1,
    fun h t hw => uniq.2.2.1 h t hw.2.2.1 hw.2.2.2.1,
    fun h t hw => uniq.2.2.2.1 h t hw.2.2.1 hw.2.2.2.1,
    fun h t hw => uniq.2.2.2.2.1 h t hw.2.2.1 hw.2.2.2.1,
    fun h t hw => uniq.2.2.2.2.2.1 h t hw.2.2.1 hw.2.2.2.1,
    fun h t hw => uniq.2.2.2.2.2.2 h t hw.2.2.1 hw.2.2.2.1⟩

/-- Conditional necessity under the witness-shaped hypothesis:
Discounted plus `WitnessOwnerUnique` gives an unpaid C-G witness.
Rows A/B are excluded since their owners are Paid at the stock,
while a residual owner is not. -/
theorem unpaidRow_of_discounted_sevenRow_of_witnessUnique {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w) (disc : Discounted c)
    (uniq : WitnessOwnerUnique c) :
    CGWitnessSufficiency.UnpaidRow c w := by
  obtain ⟨-, h, guard, residual, hmod, term, bound⟩ :=
    CGSevenRowWitness.discounted_witness disc
  have hw : WitnessOwner h c := ⟨guard, residual, hmod, term, bound⟩
  have unpaid_h : ¬ Row314CommonRank.Paid
      CGWitnessSufficiency.stock h :=
    CGSevenRowWitness.not_paid_of_residual residual
  rcases hit with ⟨t, hc, hw'⟩ | ⟨t, hc, hw'⟩ | ⟨t, hc, hw'⟩ |
    ⟨t, hc, hw'⟩ | ⟨t, hc, hw'⟩ | ⟨t, hc, hw'⟩ | ⟨t, hc, hw'⟩
  · have heq := uniq.1 h t hw hc; subst heq
    exact absurd (CGSixRowPriceIff.paid_A_stock t) unpaid_h
  · have heq := uniq.2.1 h t hw hc; subst heq
    exact absurd (CGSixRowPriceIff.paid_B_stock t) unpaid_h
  · have heq := uniq.2.2.1 h t hw hc; subst heq
    exact Or.inl ⟨t, hc, hw', unpaid_h⟩
  · have heq := uniq.2.2.2.1 h t hw hc; subst heq
    exact Or.inr (Or.inl ⟨t, hc, hw', unpaid_h⟩)
  · have heq := uniq.2.2.2.2.1 h t hw hc; subst heq
    exact Or.inr (Or.inr (Or.inl ⟨t, hc, hw', unpaid_h⟩))
  · have heq := uniq.2.2.2.2.2.1 h t hw hc; subst heq
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, hc, hw', unpaid_h⟩)))
  · have heq := uniq.2.2.2.2.2.2 h t hw hc; subst heq
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, hc, hw', unpaid_h⟩)))

/-- Both restricted iff statements under the witness-shaped
hypothesis. -/
theorem price_discounted_unpaid_of_sevenRow_of_witnessUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w)
    (uniq : WitnessOwnerUnique c) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔ Discounted c) ∧
    (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
    (weight c < weight (CGRowArithmetic.buyer w) ↔
      CGWitnessSufficiency.UnpaidRow c w) :=
  ⟨CGSevenRowPriceIff.price_iff_of_sevenRow hit,
    ⟨fun disc =>
        unpaidRow_of_discounted_sevenRow_of_witnessUnique hit disc uniq,
      CGWitnessSufficiency.discounted_of_unpaidRow⟩,
    (CGSevenRowPriceIff.price_iff_of_sevenRow hit).trans
      ⟨fun disc =>
          unpaidRow_of_discounted_sevenRow_of_witnessUnique hit disc uniq,
        CGWitnessSufficiency.discounted_of_unpaidRow⟩⟩

#print axioms witnessOwnerUnique_of_unique7
#print axioms unpaidRow_of_discounted_sevenRow_of_witnessUnique
#print axioms price_discounted_unpaid_of_sevenRow_of_witnessUnique

end CollatzConjecture.CGTerminalWitnessUnique
