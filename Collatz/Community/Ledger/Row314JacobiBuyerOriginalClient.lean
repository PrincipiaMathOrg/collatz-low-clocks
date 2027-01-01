import Collatz.Community.Ledger.Row314JacobiBuyerOriginal

namespace CollatzConjecture.Row314JacobiBuyerOriginalClient

open Row314PhysicalDegreeFamilies (buyer first)
open Row314BoardOriginalRemaining (Required Catalogued Family)
open Row314CrossedFloorBatchCriterion (Remaining weight)
open Row314JacobiBuyerOriginal (Detected Obligation second)
open HeightOneJacobiChargeSeries (atCharge observed)

theorem unique_read (u : ℕ) : ∃! i : Fin 40, Detected i (Row314CommonRank.parent (2*u)) := by
  rw [← Row314PhysicalDegreeFamilies.buyer_eq_parent]
  exact Row314JacobiBuyerOriginal.unique u

theorem literal_vacuum (b : ℕ) :
    PowerSeries.coeff b (atCharge 5889309568786) = 182 ↔ b=5889309568786 :=
  Row314JacobiBuyerOriginal.vacuum b _

theorem all_rows (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ ∀ i : Fin 40, ∀ u : ℕ, Detected i (82+576*u) → Required P u :=
  Row314JacobiBuyerOriginal.remaining_iff inv

theorem nineteen_rows (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (catalogue : ∀ i : Fin 34, Catalogued i → Family P i) :
    Remaining P ↔ ∀ i : Fin 34, ¬Catalogued i →
      ∀ u : ℕ, Detected (first i) (82+576*u) → Required P u :=
  Row314JacobiBuyerOriginal.nineteen_iff inv catalogue

theorem reaching_rows : Remaining ReachesOne ↔ ∀ i : Fin 40, Obligation ReachesOne i :=
  Row314JacobiBuyerOriginal.reachesOne_iff

theorem reaching_nineteen (catalogue : ∀ i : Fin 34, Catalogued i → Family ReachesOne i) :
    Remaining ReachesOne ↔ ∀ i : Fin 34, ¬Catalogued i → Obligation ReachesOne (first i) :=
  Row314JacobiBuyerOriginal.reachesOne_nineteen catalogue

/-- Literal degree, charge, modulus and original two-label purchase at neighbour 2. -/
theorem second_two_mod_nine (j : ℕ) :
    let B := 83382330748690+190210142896128*j
    observed (PowerSeries.coeff B (atCharge 19978949783314)) 21134460321792 ∧
    (Row314CommonRank.Below weight ReachesOne B → (ReachesOne B ↔ ReachesOne (9*B-1))) := by
  have eqn : buyer (second j) = 83382330748690+190210142896128*j := by
    change 82+576*(10224495779+12230590464*(5+3*(2+9*j)))=_
    ring
  dsimp only
  rw [← eqn]
  exact Row314JacobiBuyerOriginal.second_two_mod_nine
    OneFamilyChainEndToEnd.reachesOne_shortcut_invariant j

end CollatzConjecture.Row314JacobiBuyerOriginalClient
