import Collatz.Community.Ledger.CGAlienWitnessCharacterization

/-! Alien owners are exactly failure of witness-owner uniqueness
on the seven rows, for the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba), continuing
`CGAlienWitnessCharacterization`.  An alien owner refutes
`QuotientUnique`, hence the equivalent `WitnessOwnerUnique`.
Conversely, if witness-owner uniqueness fails at a seven-row
helper, the row-wise uniqueness clauses
(`CGWitnessUniqueRows`) supply a witness-shaped owner different
from the matching row owner: on rows A/B any witness-shaped owner
differs from the Paid row owner, and on rows C-G absence of such
an owner would give both clauses of the row uniqueness
characterization.  That owner is alien, since the other row
clauses are vacuous by pairwise disjointness of the row helper
progressions and its quotient differs from the row owner's.
Hence alien existence, failure of `WitnessOwnerUnique`,
failure of `QuotientUnique`, and failure of `PickUnique` are
all equivalent on a seven-row helper, and alien existence is
also `Discounted` together with failure of quotient uniqueness.
Whether uniqueness holds, whether an unpaid-row or alien
witness is satisfiable, the necessity projection over all 71
forms, and the unconditional full two iff statements remain
open. -/
namespace CollatzConjecture.CGAlienWitnessUniqueIff
open Row314BatchPointed (Discounted weight)
open CGTerminalWitnessUnique (WitnessOwner WitnessOwnerUnique)
open CGWitnessQuotientUnique (QuotientUnique)
open CGAlienWitnessOwner (AlienWitnessOwner)


/-- A witness-shaped owner of a row A helper different from
the row A owner is alien. -/
private theorem alien_A {h t : ℕ}
    (hw : WitnessOwner h (CGSixRowPriceIff.cA t))
    (hne : h ≠ ABWholeClassMergers.hA t) :
    AlienWitnessOwner h (CGSixRowPriceIff.cA t) (CGSixRowPriceIff.wA t) :=
  ⟨hw, CGSevenRowWitness.not_paid_of_residual hw.2.1,
      fun t' hc => by
        have ht : t = t' := CGWitnessUniqueRows.cA_inj hc
        subst ht
        exact ⟨hne, fun hdiv => hne
          (CGWitnessPickUnique.eq_of_mod_eight_div_eq hw.2.2.1
            (CGTerminalPredAll.hA_mod_eight t) hdiv)⟩,
      fun t' hc => absurd hc (CGWitnessUniqueRows.cA_ne_cB t t'),
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cA_ne_cC t t'),
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cA_ne_cD t t'),
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cA_ne_cE t t'),
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cA_ne_cF t t'),
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cA_ne_cG t t')⟩


/-- A witness-shaped owner of a row B helper different from
the row B owner is alien. -/
private theorem alien_B {h t : ℕ}
    (hw : WitnessOwner h (CGSixRowPriceIff.cB t))
    (hne : h ≠ ABWholeClassMergers.hB t) :
    AlienWitnessOwner h (CGSixRowPriceIff.cB t) (CGSixRowPriceIff.wB t) :=
  ⟨hw, CGSevenRowWitness.not_paid_of_residual hw.2.1,
      fun t' hc => absurd hc.symm (CGWitnessUniqueRows.cA_ne_cB t' t),
      fun t' hc => by
        have ht : t = t' := CGWitnessUniqueRows.cB_inj hc
        subst ht
        exact ⟨hne, fun hdiv => hne
          (CGWitnessPickUnique.eq_of_mod_eight_div_eq hw.2.2.1
            (CGTerminalPredAll.hB_mod_eight t) hdiv)⟩,
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cB_ne_cC t t'),
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cB_ne_cD t t'),
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cB_ne_cE t t'),
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cB_ne_cF t t'),
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cB_ne_cG t t')⟩


/-- A witness-shaped owner of a row C helper different from
the row C owner is alien. -/
private theorem alien_C {h t : ℕ}
    (hw : WitnessOwner h (CGRowArithmetic.cC t))
    (hne : h ≠ CGWholeClassMergers.hC t) :
    AlienWitnessOwner h (CGRowArithmetic.cC t) (CGRowArithmetic.wC t) :=
  ⟨hw, CGSevenRowWitness.not_paid_of_residual hw.2.1,
      fun t' hc => absurd hc.symm (CGWitnessUniqueRows.cA_ne_cC t' t),
      fun t' hc => absurd hc.symm (CGWitnessUniqueRows.cB_ne_cC t' t),
      fun t' hc _ => by
        have ht : t = t' := CGWitnessUniqueRows.cC_inj hc
        subst ht
        exact ⟨hne, fun hdiv => hne
          (CGWitnessPickUnique.eq_of_mod_eight_div_eq hw.2.2.1
            ((CGRowArithmetic.row_C t).2.2.2.1) hdiv)⟩,
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cC_ne_cD t t'),
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cC_ne_cE t t'),
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cC_ne_cF t t'),
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cC_ne_cG t t')⟩


/-- A witness-shaped owner of a row D helper different from
the row D owner is alien. -/
private theorem alien_D {h t : ℕ}
    (hw : WitnessOwner h (CGRowArithmetic.cD t))
    (hne : h ≠ CGWholeClassMergers.hD t) :
    AlienWitnessOwner h (CGRowArithmetic.cD t) (CGRowArithmetic.wD t) :=
  ⟨hw, CGSevenRowWitness.not_paid_of_residual hw.2.1,
      fun t' hc => absurd hc.symm (CGWitnessUniqueRows.cA_ne_cD t' t),
      fun t' hc => absurd hc.symm (CGWitnessUniqueRows.cB_ne_cD t' t),
      fun t' hc _ => absurd hc.symm (CGWitnessUniqueRows.cC_ne_cD t' t),
      fun t' hc _ => by
        have ht : t = t' := CGWitnessUniqueRows.cD_inj hc
        subst ht
        exact ⟨hne, fun hdiv => hne
          (CGWitnessPickUnique.eq_of_mod_eight_div_eq hw.2.2.1
            ((CGRowArithmetic.row_D t).2.2.2.1) hdiv)⟩,
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cD_ne_cE t t'),
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cD_ne_cF t t'),
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cD_ne_cG t t')⟩


/-- A witness-shaped owner of a row E helper different from
the row E owner is alien. -/
private theorem alien_E {h t : ℕ}
    (hw : WitnessOwner h (CGRowArithmetic.cE t))
    (hne : h ≠ CGWholeClassMergers.hE t) :
    AlienWitnessOwner h (CGRowArithmetic.cE t) (CGRowArithmetic.wE t) :=
  ⟨hw, CGSevenRowWitness.not_paid_of_residual hw.2.1,
      fun t' hc => absurd hc.symm (CGWitnessUniqueRows.cA_ne_cE t' t),
      fun t' hc => absurd hc.symm (CGWitnessUniqueRows.cB_ne_cE t' t),
      fun t' hc _ => absurd hc.symm (CGWitnessUniqueRows.cC_ne_cE t' t),
      fun t' hc _ => absurd hc.symm (CGWitnessUniqueRows.cD_ne_cE t' t),
      fun t' hc _ => by
        have ht : t = t' := CGWitnessUniqueRows.cE_inj hc
        subst ht
        exact ⟨hne, fun hdiv => hne
          (CGWitnessPickUnique.eq_of_mod_eight_div_eq hw.2.2.1
            ((CGRowArithmetic.row_E t).2.2.2.1) hdiv)⟩,
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cE_ne_cF t t'),
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cE_ne_cG t t')⟩


/-- A witness-shaped owner of a row F helper different from
the row F owner is alien. -/
private theorem alien_F {h t : ℕ}
    (hw : WitnessOwner h (CGRowArithmetic.cF t))
    (hne : h ≠ CGWholeClassMergers.hF t) :
    AlienWitnessOwner h (CGRowArithmetic.cF t) (CGRowArithmetic.wF t) :=
  ⟨hw, CGSevenRowWitness.not_paid_of_residual hw.2.1,
      fun t' hc => absurd hc.symm (CGWitnessUniqueRows.cA_ne_cF t' t),
      fun t' hc => absurd hc.symm (CGWitnessUniqueRows.cB_ne_cF t' t),
      fun t' hc _ => absurd hc.symm (CGWitnessUniqueRows.cC_ne_cF t' t),
      fun t' hc _ => absurd hc.symm (CGWitnessUniqueRows.cD_ne_cF t' t),
      fun t' hc _ => absurd hc.symm (CGWitnessUniqueRows.cE_ne_cF t' t),
      fun t' hc _ => by
        have ht : t = t' := CGWitnessUniqueRows.cF_inj hc
        subst ht
        exact ⟨hne, fun hdiv => hne
          (CGWitnessPickUnique.eq_of_mod_eight_div_eq hw.2.2.1
            ((CGRowArithmetic.row_F t).2.2.2.1) hdiv)⟩,
      fun t' hc _ => absurd hc (CGWitnessUniqueRows.cF_ne_cG t t')⟩


/-- A witness-shaped owner of a row G helper different from
the row G owner is alien. -/
private theorem alien_G {h t : ℕ}
    (hw : WitnessOwner h (CGRowArithmetic.cG t))
    (hne : h ≠ CGWholeClassMergers.hG t) :
    AlienWitnessOwner h (CGRowArithmetic.cG t) (CGRowArithmetic.wG t) :=
  ⟨hw, CGSevenRowWitness.not_paid_of_residual hw.2.1,
      fun t' hc => absurd hc.symm (CGWitnessUniqueRows.cA_ne_cG t' t),
      fun t' hc => absurd hc.symm (CGWitnessUniqueRows.cB_ne_cG t' t),
      fun t' hc _ => absurd hc.symm (CGWitnessUniqueRows.cC_ne_cG t' t),
      fun t' hc _ => absurd hc.symm (CGWitnessUniqueRows.cD_ne_cG t' t),
      fun t' hc _ => absurd hc.symm (CGWitnessUniqueRows.cE_ne_cG t' t),
      fun t' hc _ => absurd hc.symm (CGWitnessUniqueRows.cF_ne_cG t' t),
      fun t' hc _ => by
        have ht : t = t' := CGWitnessUniqueRows.cG_inj hc
        subst ht
        exact ⟨hne, fun hdiv => hne
          (CGWitnessPickUnique.eq_of_mod_eight_div_eq hw.2.2.1
            ((CGRowArithmetic.row_G t).2.2.2.1) hdiv)⟩⟩


/-- On a seven-row helper, an alien owner exists exactly when
witness-owner uniqueness fails. -/
theorem exists_alienWitnessOwner_iff_not_witnessOwnerUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (∃ h, AlienWitnessOwner h c w) ↔
      ¬ WitnessOwnerUnique c := by
  constructor
  · rintro ⟨h, alien⟩ uniq
    exact CGAlienWitnessCharacterization.not_alienWitnessOwner_of_quotientUnique hit
      (CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.1 uniq) h alien
  · intro huniq
    rcases hit with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ |
      ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ |
      ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩

    · obtain ⟨h, hw⟩ := not_forall.mp (fun hall => huniq
        ((CGWitnessUniqueRows.witnessOwnerUnique_cA_iff_no_witness t).2 hall))
      have hw' : WitnessOwner h (CGSixRowPriceIff.cA t) := not_not.mp hw
      refine ⟨h, alien_A hw' ?_⟩
      intro heq
      rw [heq] at hw'
      exact CGWitnessOwnerRows.not_witnessOwner_A t hw'

    · obtain ⟨h, hw⟩ := not_forall.mp (fun hall => huniq
        ((CGWitnessUniqueRows.witnessOwnerUnique_cB_iff_no_witness t).2 hall))
      have hw' : WitnessOwner h (CGSixRowPriceIff.cB t) := not_not.mp hw
      refine ⟨h, alien_B hw' ?_⟩
      intro heq
      rw [heq] at hw'
      exact CGWitnessOwnerRows.not_witnessOwner_B t hw'

    · by_cases hex : ∃ h, WitnessOwner h (CGRowArithmetic.cC t) ∧
          h ≠ CGWholeClassMergers.hC t
      · obtain ⟨h, hw, hne⟩ := hex
        exact ⟨h, alien_C hw hne⟩
      · exfalso
        apply huniq
        rw [CGWitnessUniqueRows.witnessOwnerUnique_cC_iff t]
        constructor
        · intro paid h hw
          by_cases heq : h = CGWholeClassMergers.hC t
          · rw [heq] at hw
            exact (CGWitnessOwnerRows.witnessOwner_C_iff_not_paid t).1 hw paid
          · exact hex ⟨h, hw, heq⟩
        · intro h₁ h₂ hw₁ hw₂
          have e₁ : h₁ = CGWholeClassMergers.hC t := by
            by_contra hne
            exact hex ⟨h₁, hw₁, hne⟩
          have e₂ : h₂ = CGWholeClassMergers.hC t := by
            by_contra hne
            exact hex ⟨h₂, hw₂, hne⟩
          rw [e₁, e₂]

    · by_cases hex : ∃ h, WitnessOwner h (CGRowArithmetic.cD t) ∧
          h ≠ CGWholeClassMergers.hD t
      · obtain ⟨h, hw, hne⟩ := hex
        exact ⟨h, alien_D hw hne⟩
      · exfalso
        apply huniq
        rw [CGWitnessUniqueRows.witnessOwnerUnique_cD_iff t]
        constructor
        · intro paid h hw
          by_cases heq : h = CGWholeClassMergers.hD t
          · rw [heq] at hw
            exact (CGWitnessOwnerRows.witnessOwner_D_iff_not_paid t).1 hw paid
          · exact hex ⟨h, hw, heq⟩
        · intro h₁ h₂ hw₁ hw₂
          have e₁ : h₁ = CGWholeClassMergers.hD t := by
            by_contra hne
            exact hex ⟨h₁, hw₁, hne⟩
          have e₂ : h₂ = CGWholeClassMergers.hD t := by
            by_contra hne
            exact hex ⟨h₂, hw₂, hne⟩
          rw [e₁, e₂]

    · by_cases hex : ∃ h, WitnessOwner h (CGRowArithmetic.cE t) ∧
          h ≠ CGWholeClassMergers.hE t
      · obtain ⟨h, hw, hne⟩ := hex
        exact ⟨h, alien_E hw hne⟩
      · exfalso
        apply huniq
        rw [CGWitnessUniqueRows.witnessOwnerUnique_cE_iff t]
        constructor
        · intro paid h hw
          by_cases heq : h = CGWholeClassMergers.hE t
          · rw [heq] at hw
            exact (CGWitnessOwnerRows.witnessOwner_E_iff_not_paid t).1 hw paid
          · exact hex ⟨h, hw, heq⟩
        · intro h₁ h₂ hw₁ hw₂
          have e₁ : h₁ = CGWholeClassMergers.hE t := by
            by_contra hne
            exact hex ⟨h₁, hw₁, hne⟩
          have e₂ : h₂ = CGWholeClassMergers.hE t := by
            by_contra hne
            exact hex ⟨h₂, hw₂, hne⟩
          rw [e₁, e₂]

    · by_cases hex : ∃ h, WitnessOwner h (CGRowArithmetic.cF t) ∧
          h ≠ CGWholeClassMergers.hF t
      · obtain ⟨h, hw, hne⟩ := hex
        exact ⟨h, alien_F hw hne⟩
      · exfalso
        apply huniq
        rw [CGWitnessUniqueRows.witnessOwnerUnique_cF_iff t]
        constructor
        · intro paid h hw
          by_cases heq : h = CGWholeClassMergers.hF t
          · rw [heq] at hw
            exact (CGWitnessOwnerRows.witnessOwner_F_iff_not_paid t).1 hw paid
          · exact hex ⟨h, hw, heq⟩
        · intro h₁ h₂ hw₁ hw₂
          have e₁ : h₁ = CGWholeClassMergers.hF t := by
            by_contra hne
            exact hex ⟨h₁, hw₁, hne⟩
          have e₂ : h₂ = CGWholeClassMergers.hF t := by
            by_contra hne
            exact hex ⟨h₂, hw₂, hne⟩
          rw [e₁, e₂]

    · by_cases hex : ∃ h, WitnessOwner h (CGRowArithmetic.cG t) ∧
          h ≠ CGWholeClassMergers.hG t
      · obtain ⟨h, hw, hne⟩ := hex
        exact ⟨h, alien_G hw hne⟩
      · exfalso
        apply huniq
        rw [CGWitnessUniqueRows.witnessOwnerUnique_cG_iff t]
        constructor
        · intro paid h hw
          by_cases heq : h = CGWholeClassMergers.hG t
          · rw [heq] at hw
            exact (CGWitnessOwnerRows.witnessOwner_G_iff_not_paid t).1 hw paid
          · exact hex ⟨h, hw, heq⟩
        · intro h₁ h₂ hw₁ hw₂
          have e₁ : h₁ = CGWholeClassMergers.hG t := by
            by_contra hne
            exact hex ⟨h₁, hw₁, hne⟩
          have e₂ : h₂ = CGWholeClassMergers.hG t := by
            by_contra hne
            exact hex ⟨h₂, hw₂, hne⟩
          rw [e₁, e₂]


/-- On a seven-row helper, an alien owner exists exactly when
quotient uniqueness fails. -/
theorem exists_alienWitnessOwner_iff_not_quotientUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (∃ h, AlienWitnessOwner h c w) ↔
      ¬ QuotientUnique c := by
  rw [exists_alienWitnessOwner_iff_not_witnessOwnerUnique hit]
  constructor
  · intro huniq quot
    exact huniq (CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.2 quot)
  · intro hquot uniq
    exact hquot (CGWitnessQuotientUnique.witnessOwnerUnique_iff_quotientUnique.1 uniq)

/-- On a seven-row helper, an alien owner exists exactly when
pick uniqueness fails. -/
theorem exists_alienWitnessOwner_iff_not_pickUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (∃ h, AlienWitnessOwner h c w) ↔
      ¬ CGWitnessPickUnique.PickUnique c := by
  rw [exists_alienWitnessOwner_iff_not_witnessOwnerUnique hit]
  constructor
  · intro huniq pickUniq
    exact huniq (CGWitnessPickUnique.witnessOwnerUnique_iff_pickUnique.2 pickUniq)
  · intro hpick uniq
    exact hpick (CGWitnessPickUnique.witnessOwnerUnique_iff_pickUnique.1 uniq)

/-- Quotient uniqueness at a seven-row helper is exactly the
absence of alien owners there. -/
theorem quotientUnique_iff_not_exists_alienWitnessOwner
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    QuotientUnique c ↔
      ¬ ∃ h, AlienWitnessOwner h c w := by
  constructor
  · intro quot ⟨h, alien⟩
    exact CGAlienWitnessCharacterization.not_alienWitnessOwner_of_quotientUnique hit quot h alien
  · intro hnone
    by_contra hquot
    exact hnone
      ((exists_alienWitnessOwner_iff_not_quotientUnique hit).2
        hquot)

/-- On a seven-row helper, an alien owner exists exactly when
the helper is `Discounted` and quotient uniqueness fails; the
`Discounted` clause is in fact implied by failure of quotient
uniqueness there. -/
theorem exists_alienWitnessOwner_iff_discounted_and_not_quotientUnique
    {c w : ℕ} (hit : CGSevenRowPriceIff.SevenRow c w) :
    (∃ h, AlienWitnessOwner h c w) ↔
      Discounted c ∧ ¬ QuotientUnique c := by
  constructor
  · rintro ⟨h, alien⟩
    exact ⟨CGAlienWitnessCharacterization.discounted_of_alienWitnessOwner hit alien,
      (exists_alienWitnessOwner_iff_not_quotientUnique hit).1
        ⟨h, alien⟩⟩
  · rintro ⟨-, hquot⟩
    exact (exists_alienWitnessOwner_iff_not_quotientUnique hit).2
      hquot

#print axioms exists_alienWitnessOwner_iff_not_witnessOwnerUnique
#print axioms exists_alienWitnessOwner_iff_not_quotientUnique
#print axioms exists_alienWitnessOwner_iff_not_pickUnique
#print axioms quotientUnique_iff_not_exists_alienWitnessOwner
#print axioms
  exists_alienWitnessOwner_iff_discounted_and_not_quotientUnique

end CollatzConjecture.CGAlienWitnessUniqueIff
