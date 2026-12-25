import Collatz.Community.Ledger.EPeakDcThresholdsExt322

-- Second competitor / component-minimal Source purchase (abstract core).
-- Component-minimal, convergent, not-stalled, second-competitor and
-- purchase are caller predicates; note identification is NOT claimed.
-- open_steps_iff purchase and both open steps remain open.
-- Collatz not proved.

namespace CollatzConjecture.SecondCompetitorPurchase

/-- Interface: a component-minimal convergent Source that is not
stalled forces a purchase; a finite second competitor on an
unaffected ray also forces a purchase. -/
structure PurchaseRule (ComponentMinimal Convergent NotStalled
    SecondCompetitor Purchase : ℕ → Prop) : Prop where
  minimal_forces : ∀ x : ℕ, ComponentMinimal x → Convergent x →
    NotStalled x → Purchase x
  competitor_forces : ∀ x : ℕ, SecondCompetitor x → Purchase x

theorem purchase_of_minimal {ComponentMinimal Convergent NotStalled
    SecondCompetitor Purchase : ℕ → Prop}
    (h : PurchaseRule ComponentMinimal Convergent NotStalled
      SecondCompetitor Purchase)
    {x : ℕ} (hm : ComponentMinimal x) (hc : Convergent x)
    (hs : NotStalled x) : Purchase x :=
  h.minimal_forces x hm hc hs

theorem purchase_of_competitor {ComponentMinimal Convergent NotStalled
    SecondCompetitor Purchase : ℕ → Prop}
    (h : PurchaseRule ComponentMinimal Convergent NotStalled
      SecondCompetitor Purchase)
    {x : ℕ} (hcomp : SecondCompetitor x) : Purchase x :=
  h.competitor_forces x hcomp

/-- Dichotomy form: either route yields the purchase. -/
theorem purchase_dichotomy {ComponentMinimal Convergent NotStalled
    SecondCompetitor Purchase : ℕ → Prop}
    (h : PurchaseRule ComponentMinimal Convergent NotStalled
      SecondCompetitor Purchase)
    {x : ℕ}
    (hroute : SecondCompetitor x ∨
      (ComponentMinimal x ∧ Convergent x ∧ NotStalled x)) :
    Purchase x := by
  rcases hroute with hcomp | ⟨hm, hc, hs⟩
  · exact h.competitor_forces x hcomp
  · exact h.minimal_forces x hm hc hs

/-- Contrapositive: no purchase blocks both routes. -/
theorem not_routes_of_not_purchase {ComponentMinimal Convergent
    NotStalled SecondCompetitor Purchase : ℕ → Prop}
    (h : PurchaseRule ComponentMinimal Convergent NotStalled
      SecondCompetitor Purchase)
    {x : ℕ} (hnot : ¬ Purchase x) :
    ¬ SecondCompetitor x ∧
      ¬ (ComponentMinimal x ∧ Convergent x ∧ NotStalled x) :=
  ⟨fun hcomp => hnot (h.competitor_forces x hcomp),
   fun hmcs => hnot (h.minimal_forces x hmcs.1 hmcs.2.1 hmcs.2.2)⟩

end CollatzConjecture.SecondCompetitorPurchase
