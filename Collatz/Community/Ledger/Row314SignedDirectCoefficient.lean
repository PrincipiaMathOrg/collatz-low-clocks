import Collatz.Community.Ledger.Row314SignedDirectCatalogue
import Collatz.Community.Ledger.Row314ExactRunJacobi

namespace CollatzConjecture.Row314SignedDirectCoefficient
open Row314SignedDirectBuyer (Chart buyer)
open Row314SignedDirectCatalogue (charts)
open HeightOneJacobiChargeSeries (observed atCharge)

/-- Select the actual affine trajectory chart using its charged Fourier coefficient. -/
theorem select (c : Chart) (u : ℕ) :
    observed (PowerSeries.coeff (buyer u) (atCharge (buyer c.start))) (576*c.period) ↔
      ∃ j, u=c.start+c.period*j := by
  apply Row314ExactRunJacobi.at_progression c.start c.period u (6+(c.clock-6)) 2
  simp only [Row314SignedDirectBuyer.Chart.period,pow_add]
  ring

/-- The accepted coefficient at this buyer and the two actual ordinary traces give the original conclusion. -/
theorem original (c : Chart) (listed : c ∈ charts) (u : ℕ)
    (hit : observed (PowerSeries.coeff (buyer u) (atCharge (buyer c.start))) (576*c.period))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    P (buyer u) ↔ P (9*buyer u-1) := by
  obtain ⟨j,rfl⟩ := (select c u).mp hit
  exact Row314SignedDirectBuyer.whole (Row314SignedDirectCatalogue.certified c listed) j inv

#print axioms select
#print axioms original
end CollatzConjecture.Row314SignedDirectCoefficient
