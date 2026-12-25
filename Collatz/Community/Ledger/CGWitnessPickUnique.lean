import Collatz.Community.Ledger.CGSevenRowTwoIff

/-! Pick-level reduction of witness-owner uniqueness for the
conditional discount test (notes n-2d3dd0019b, n-43c0fecfba).
`Row314CompFiveLocate.pick_spec` says the selected contact at `q`
has claim value `2098 + 2304 * q`, so `pick` itself is injective:
equal picks force equal quotients. A witness-shaped owner has
residue `7` mod `8`, hence is determined by its quotient, and
therefore by its pick. Consequently `WitnessOwnerUnique c` is
equivalent to the pick-level statement `PickUnique c`: every
witness-shaped owner of a seven-row helper selects the same
contact as the matching row owner. This does not prove either
statement; it isolates exactly what a necessity projection must
classify, namely the pick of a Discounted witness. Whether
`PickUnique` holds, the necessity projection over all 71 forms,
and the unconditional full two iff statements remain open; no
claim that an unpaid-row witness is satisfiable. -/
namespace CollatzConjecture.CGWitnessPickUnique
open Row314BatchPointed (Discounted weight)
open CGTerminalWitnessUnique (WitnessOwner WitnessOwnerUnique)
open Row314CompFiveLocate (pick pick_spec)

/-- `pick` is injective: the selected contact's claim value is
`2098 + 2304 * q`, which determines `q`. -/
theorem pick_injective {a b : ℕ} (h : pick a = pick b) : a = b := by
  obtain ⟨za, hpa, -, hva, -⟩ := pick_spec a
  obtain ⟨zb, hpb, -, hvb, -⟩ := pick_spec b
  have hzz : za = zb :=
    Option.some.inj (hpa.symm.trans (h.trans hpb))
  subst hzz
  omega

/-- Residue `7` mod `8` plus the quotient determines the owner. -/
theorem eq_of_mod_eight_div_eq {x y : ℕ}
    (hx : x % 8 = 7) (hy : y % 8 = 7) (hdiv : x / 8 = y / 8) :
    x = y := by
  omega

/-- A witness-shaped owner is determined by its pick: if it
selects the same contact as a residue-`7` owner `y`, it is `y`. -/
theorem witnessOwner_eq_of_pick_eq {x y c : ℕ}
    (hw : WitnessOwner x c) (hy : y % 8 = 7)
    (h : pick (x / 8) = pick (y / 8)) : x = y :=
  eq_of_mod_eight_div_eq hw.2.2.1 hy (pick_injective h)

/-- Two witness-shaped owners of the same helper selecting the
same contact are equal. -/
theorem witnessOwner_subsingleton_of_pick_eq {x y c : ℕ}
    (hx : WitnessOwner x c) (hy : WitnessOwner y c)
    (h : pick (x / 8) = pick (y / 8)) : x = y :=
  witnessOwner_eq_of_pick_eq hx hy.2.2.1 h

/-- Pick-level form of witness-owner uniqueness: every
witness-shaped owner of a seven-row helper selects the matching
row owner's contact. -/
def PickUnique (c : ℕ) : Prop :=
  (∀ h t, WitnessOwner h c → c = CGSixRowPriceIff.cA t →
    pick (h / 8) = pick (ABWholeClassMergers.hA t / 8)) ∧
  (∀ h t, WitnessOwner h c → c = CGSixRowPriceIff.cB t →
    pick (h / 8) = pick (ABWholeClassMergers.hB t / 8)) ∧
  (∀ h t, WitnessOwner h c → c = CGRowArithmetic.cC t →
    pick (h / 8) = pick (CGWholeClassMergers.hC t / 8)) ∧
  (∀ h t, WitnessOwner h c → c = CGRowArithmetic.cD t →
    pick (h / 8) = pick (CGWholeClassMergers.hD t / 8)) ∧
  (∀ h t, WitnessOwner h c → c = CGRowArithmetic.cE t →
    pick (h / 8) = pick (CGWholeClassMergers.hE t / 8)) ∧
  (∀ h t, WitnessOwner h c → c = CGRowArithmetic.cF t →
    pick (h / 8) = pick (CGWholeClassMergers.hF t / 8)) ∧
  (∀ h t, WitnessOwner h c → c = CGRowArithmetic.cG t →
    pick (h / 8) = pick (CGWholeClassMergers.hG t / 8))

/-- Witness-owner uniqueness is exactly pick-level uniqueness. -/
theorem witnessOwnerUnique_iff_pickUnique {c : ℕ} :
    WitnessOwnerUnique c ↔ PickUnique c := by
  constructor
  · intro uniq
    refine ⟨fun h t hw hc => ?_, fun h t hw hc => ?_,
      fun h t hw hc => ?_, fun h t hw hc => ?_,
      fun h t hw hc => ?_, fun h t hw hc => ?_,
      fun h t hw hc => ?_⟩
    · rw [uniq.1 h t hw hc]
    · rw [uniq.2.1 h t hw hc]
    · rw [uniq.2.2.1 h t hw hc]
    · rw [uniq.2.2.2.1 h t hw hc]
    · rw [uniq.2.2.2.2.1 h t hw hc]
    · rw [uniq.2.2.2.2.2.1 h t hw hc]
    · rw [uniq.2.2.2.2.2.2 h t hw hc]
  · intro pickUniq
    refine ⟨fun h t hw hc => ?_, fun h t hw hc => ?_,
      fun h t hw hc => ?_, fun h t hw hc => ?_,
      fun h t hw hc => ?_, fun h t hw hc => ?_,
      fun h t hw hc => ?_⟩
    · exact witnessOwner_eq_of_pick_eq hw
        (CGTerminalPredAll.hA_mod_eight t) (pickUniq.1 h t hw hc)
    · exact witnessOwner_eq_of_pick_eq hw
        (CGTerminalPredAll.hB_mod_eight t) (pickUniq.2.1 h t hw hc)
    · exact witnessOwner_eq_of_pick_eq hw
        (CGRowArithmetic.row_C t).2.2.2.1 (pickUniq.2.2.1 h t hw hc)
    · exact witnessOwner_eq_of_pick_eq hw
        (CGRowArithmetic.row_D t).2.2.2.1
        (pickUniq.2.2.2.1 h t hw hc)
    · exact witnessOwner_eq_of_pick_eq hw
        (CGRowArithmetic.row_E t).2.2.2.1
        (pickUniq.2.2.2.2.1 h t hw hc)
    · exact witnessOwner_eq_of_pick_eq hw
        (CGRowArithmetic.row_F t).2.2.2.1
        (pickUniq.2.2.2.2.2.1 h t hw hc)
    · exact witnessOwner_eq_of_pick_eq hw
        (CGRowArithmetic.row_G t).2.2.2.1
        (pickUniq.2.2.2.2.2.2 h t hw hc)

/-- The seven-row two iff statements under pick-level uniqueness. -/
theorem two_iff_of_sevenRow_of_pickUnique {c w : ℕ}
    (pickUniq : PickUnique c)
    (hit : CGSevenRowPriceIff.SevenRow c w) :
    (weight c < weight (CGRowArithmetic.buyer w) ↔ Discounted c) ∧
    (Discounted c ↔ CGWitnessSufficiency.UnpaidRow c w) ∧
    (weight c < weight (CGRowArithmetic.buyer w) ↔
      CGWitnessSufficiency.UnpaidRow c w) :=
  CGSevenRowTwoIff.two_iff_of_sevenRow_of_unique
    (witnessOwnerUnique_iff_pickUnique.2 pickUniq) hit

#print axioms pick_injective
#print axioms witnessOwner_eq_of_pick_eq
#print axioms witnessOwnerUnique_iff_pickUnique
#print axioms two_iff_of_sevenRow_of_pickUnique

end CollatzConjecture.CGWitnessPickUnique
