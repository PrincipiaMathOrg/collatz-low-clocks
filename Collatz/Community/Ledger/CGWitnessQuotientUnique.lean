import Collatz.Community.Ledger.CGWitnessPickUnique

/-! Quotient-level form of witness-owner uniqueness for the
conditional discount test (notes n-2d3dd0019b, n-43c0fecfba).
`CGWitnessPickUnique.pick_injective` says `pick` is injective, so
the pick-level hypothesis `PickUnique c` is exactly the quotient
statement `QuotientUnique c`: every witness-shaped owner of a
seven-row helper has the same `h / 8` quotient as the matching row
owner. Hence all three hypotheses `WitnessOwnerUnique`,
`PickUnique` and `QuotientUnique` are equivalent, and the seven-row
two iff statements hold under the quotient form. On rows A/B the
pick (equivalently quotient) clause at `cA t` / `cB t` is moreover
equivalent to there being no witness-shaped owner at all, since the
matching row owner is Paid and therefore not witness-shaped; under
`PickUnique`/`QuotientUnique` at `cA t` or `cB t` those helpers are
not Discounted. Whether any of the three equivalent uniqueness
hypotheses holds, the necessity projection over all 71 forms, and
the unconditional full two iff statements remain open; no claim
that an unpaid-row witness is satisfiable. -/
namespace CollatzConjecture.CGWitnessQuotientUnique
open Row314BatchPointed (Discounted weight)
open CGTerminalWitnessUnique (WitnessOwner WitnessOwnerUnique)
open CGWitnessPickUnique (PickUnique pick_injective
  witnessOwner_eq_of_pick_eq eq_of_mod_eight_div_eq)
open Row314CompFiveLocate (pick)

/-- Quotient-level form of witness-owner uniqueness: every
witness-shaped owner of a seven-row helper has the matching row
owner's `h / 8` quotient. -/
def QuotientUnique (c : ℕ) : Prop :=
  (∀ h t, WitnessOwner h c → c = CGSixRowPriceIff.cA t →
    h / 8 = ABWholeClassMergers.hA t / 8) ∧
  (∀ h t, WitnessOwner h c → c = CGSixRowPriceIff.cB t →
    h / 8 = ABWholeClassMergers.hB t / 8) ∧
  (∀ h t, WitnessOwner h c → c = CGRowArithmetic.cC t →
    h / 8 = CGWholeClassMergers.hC t / 8) ∧
  (∀ h t, WitnessOwner h c → c = CGRowArithmetic.cD t →
    h / 8 = CGWholeClassMergers.hD t / 8) ∧
  (∀ h t, WitnessOwner h c → c = CGRowArithmetic.cE t →
    h / 8 = CGWholeClassMergers.hE t / 8) ∧
  (∀ h t, WitnessOwner h c → c = CGRowArithmetic.cF t →
    h / 8 = CGWholeClassMergers.hF t / 8) ∧
  (∀ h t, WitnessOwner h c → c = CGRowArithmetic.cG t →
    h / 8 = CGWholeClassMergers.hG t / 8)

/-- Pick-level uniqueness is exactly quotient-level uniqueness,
by injectivity of `pick`. -/
theorem quotientUnique_iff_pickUnique {c : ℕ} :
    QuotientUnique c ↔ PickUnique c := by
  constructor
  · intro quot
    refine ⟨fun h t hw hc => ?_, fun h t hw hc => ?_,
      fun h t hw hc => ?_, fun h t hw hc => ?_,
      fun h t hw hc => ?_, fun h t hw hc => ?_,
      fun h t hw hc => ?_⟩
    · rw [quot.1 h t hw hc]
    · rw [quot.2.1 h t hw hc]
    · rw [quot.2.2.1 h t hw hc]
    · rw [quot.2.2.2.1 h t hw hc]
    · rw [quot.2.2.2.2.1 h t hw hc]
    · rw [quot.2.2.2.2.2.1 h t hw hc]
    · rw [quot.2.2.2.2.2.2 h t hw hc]
  · intro pickUniq
    refine ⟨fun h t hw hc => pick_injective (pickUniq.1 h t hw hc),
      fun h t hw hc => pick_injective (pickUniq.2.1 h t hw hc),
      fun h t hw hc => pick_injective (pickUniq.2.2.1 h t hw hc),
      fun h t hw hc => pick_injective (pickUniq.2.2.2.1 h t hw hc),
      fun h t hw hc => pick_injective (pickUniq.2.2.2.2.1 h t hw hc),
      fun h t hw hc =>
        pick_injective (pickUniq.2.2.2.2.2.1 h t hw hc),
      fun h t hw hc =>
        pick_injective (pickUniq.2.2.2.2.2.2 h t hw hc)⟩

/-- Witness-owner uniqueness is exactly quotient-level uniqueness. -/
theorem witnessOwnerUnique_iff_quotientUnique {c : ℕ} :
    WitnessOwnerUnique c ↔ QuotientUnique c :=
  CGWitnessPickUnique.witnessOwnerUnique_iff_pickUnique.trans
    quotientUnique_iff_pickUnique.symm

/-- The seven-row two iff statements under quotient uniqueness. -/
theorem two_iff_of_sevenRow_of_quotientUnique {c w : ℕ}
    (quot : QuotientUnique c)
    (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔ Discounted c) ∧
    (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
    (weight c < weight (CGRowArithmetic.buyer w) ↔
      CGWitnessSufficiency.UnpaidRow c w) :=
  CGWitnessPickUnique.two_iff_of_sevenRow_of_pickUnique
    (quotientUnique_iff_pickUnique.1 quot) hit

/-- The row A pick clause at `cA t` is equivalent to there being
no witness-shaped owner of `cA t` at all. -/
theorem pick_clause_A_iff_no_witness (t : ℕ) :
    (∀ h t', WitnessOwner h (CGSixRowPriceIff.cA t) →
      CGSixRowPriceIff.cA t = CGSixRowPriceIff.cA t' →
      pick (h / 8) = pick (ABWholeClassMergers.hA t' / 8)) ↔
      ∀ h, ¬ WitnessOwner h (CGSixRowPriceIff.cA t) := by
  constructor
  · intro clause h hw
    have heq : h = ABWholeClassMergers.hA t :=
      witnessOwner_eq_of_pick_eq hw
        (CGTerminalPredAll.hA_mod_eight t) (clause h t hw rfl)
    rw [heq] at hw
    exact CGWitnessOwnerRows.not_witnessOwner_A t hw
  · intro none h _ hw _
    exact absurd hw (none h)

/-- The row B pick clause at `cB t` is equivalent to there being
no witness-shaped owner of `cB t` at all. -/
theorem pick_clause_B_iff_no_witness (t : ℕ) :
    (∀ h t', WitnessOwner h (CGSixRowPriceIff.cB t) →
      CGSixRowPriceIff.cB t = CGSixRowPriceIff.cB t' →
      pick (h / 8) = pick (ABWholeClassMergers.hB t' / 8)) ↔
      ∀ h, ¬ WitnessOwner h (CGSixRowPriceIff.cB t) := by
  constructor
  · intro clause h hw
    have heq : h = ABWholeClassMergers.hB t :=
      witnessOwner_eq_of_pick_eq hw
        (CGTerminalPredAll.hB_mod_eight t) (clause h t hw rfl)
    rw [heq] at hw
    exact CGWitnessOwnerRows.not_witnessOwner_B t hw
  · intro none h _ hw _
    exact absurd hw (none h)

/-- The row A quotient clause at `cA t` is equivalent to there
being no witness-shaped owner of `cA t` at all. -/
theorem quotient_clause_A_iff_no_witness (t : ℕ) :
    (∀ h t', WitnessOwner h (CGSixRowPriceIff.cA t) →
      CGSixRowPriceIff.cA t = CGSixRowPriceIff.cA t' →
      h / 8 = ABWholeClassMergers.hA t' / 8) ↔
      ∀ h, ¬ WitnessOwner h (CGSixRowPriceIff.cA t) := by
  constructor
  · intro clause h hw
    have heq : h = ABWholeClassMergers.hA t :=
      eq_of_mod_eight_div_eq hw.2.2.1
        (CGTerminalPredAll.hA_mod_eight t) (clause h t hw rfl)
    rw [heq] at hw
    exact CGWitnessOwnerRows.not_witnessOwner_A t hw
  · intro none h _ hw _
    exact absurd hw (none h)

/-- The row B quotient clause at `cB t` is equivalent to there
being no witness-shaped owner of `cB t` at all. -/
theorem quotient_clause_B_iff_no_witness (t : ℕ) :
    (∀ h t', WitnessOwner h (CGSixRowPriceIff.cB t) →
      CGSixRowPriceIff.cB t = CGSixRowPriceIff.cB t' →
      h / 8 = ABWholeClassMergers.hB t' / 8) ↔
      ∀ h, ¬ WitnessOwner h (CGSixRowPriceIff.cB t) := by
  constructor
  · intro clause h hw
    have heq : h = ABWholeClassMergers.hB t :=
      eq_of_mod_eight_div_eq hw.2.2.1
        (CGTerminalPredAll.hB_mod_eight t) (clause h t hw rfl)
    rw [heq] at hw
    exact CGWitnessOwnerRows.not_witnessOwner_B t hw
  · intro none h _ hw _
    exact absurd hw (none h)

/-- Under pick uniqueness at `cA t`, `cA t` is not Discounted. -/
theorem not_discounted_cA_of_pickUnique (t : ℕ)
    (pickUniq : PickUnique (CGSixRowPriceIff.cA t)) :
    ¬ Discounted (CGSixRowPriceIff.cA t) :=
  CGWitnessOwnerRows.not_discounted_cA_of_unique t
    (CGWitnessPickUnique.witnessOwnerUnique_iff_pickUnique.2 pickUniq)

/-- Under pick uniqueness at `cB t`, `cB t` is not Discounted. -/
theorem not_discounted_cB_of_pickUnique (t : ℕ)
    (pickUniq : PickUnique (CGSixRowPriceIff.cB t)) :
    ¬ Discounted (CGSixRowPriceIff.cB t) :=
  CGWitnessOwnerRows.not_discounted_cB_of_unique t
    (CGWitnessPickUnique.witnessOwnerUnique_iff_pickUnique.2 pickUniq)

/-- Under quotient uniqueness at `cA t`, `cA t` is not Discounted. -/
theorem not_discounted_cA_of_quotientUnique (t : ℕ)
    (quot : QuotientUnique (CGSixRowPriceIff.cA t)) :
    ¬ Discounted (CGSixRowPriceIff.cA t) :=
  not_discounted_cA_of_pickUnique t
    (quotientUnique_iff_pickUnique.1 quot)

/-- Under quotient uniqueness at `cB t`, `cB t` is not Discounted. -/
theorem not_discounted_cB_of_quotientUnique (t : ℕ)
    (quot : QuotientUnique (CGSixRowPriceIff.cB t)) :
    ¬ Discounted (CGSixRowPriceIff.cB t) :=
  not_discounted_cB_of_pickUnique t
    (quotientUnique_iff_pickUnique.1 quot)

#print axioms quotientUnique_iff_pickUnique
#print axioms witnessOwnerUnique_iff_quotientUnique
#print axioms two_iff_of_sevenRow_of_quotientUnique
#print axioms pick_clause_A_iff_no_witness
#print axioms quotient_clause_B_iff_no_witness
#print axioms not_discounted_cA_of_quotientUnique

end CollatzConjecture.CGWitnessQuotientUnique
