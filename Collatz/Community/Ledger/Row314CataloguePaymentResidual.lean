import Collatz.Community.Ledger.Row314OriginalBuyerCut
import Collatz.Community.Ledger.Row314CataloguePayments

namespace CollatzConjecture.Row314CataloguePaymentResidual

open Row314ForwardedCatalogue (Entry)
open HeightOneJacobiChargeSeries (observed atCharge)

/-- A positive table decision at the buyer's actual coefficient degree. -/
def Licensed (B : ℕ) : Prop :=
  ∃ (g : List Entry), g ∈ Row314CataloguePayments.groups ∧ ∃ (e : Entry), e ∈ g ∧
    observed (PowerSeries.coeff B (atCharge (82+576*e.residue))) (2^6*3^(2+e.depth))

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔
      ∀ u, ¬Licensed (82+576*u) → Row314BoardOriginalRemaining.Required P u := by
  apply Row314OriginalBuyerCut.remaining_iff inv Licensed
  rintro u ⟨g,hg,e,he,hit⟩ below
  exact Row314CataloguePayments.selected hg he hit inv below

end CollatzConjecture.Row314CataloguePaymentResidual
