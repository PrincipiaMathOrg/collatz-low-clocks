import Collatz.Community.Ledger.OriginalSparsePaidUpper
import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-!
The historical R4 comparison can be trimmed by any original-rank cover,
separately for divergence and for nontrivial cycles.
-/

namespace CollatzConjecture.OriginalSparseR4Components

open Function OneFamilyResidual TriplingOneFamilySparseRequests
open OriginalSparseFirstFailure (Sparse upper)
open OriginalSparseComponentSeparation
open TriplingForwardBandResidual (ResidualBand)
open TriplingFullHorizonResidual (Residual4 outside_r4_step)

/-- The historic R4 test and any further original-rank cover remove only
comparisons where the first failure of a single invariant label cannot lie. -/
theorem constant_iff_r4_except {P F : ℕ → Prop}
    (closed : StepOn F) (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0 < n → (P n ↔ P 1)) ↔
      ∀ B, 0 < B → Sparse B → Residual4 B → ¬ F B → Q P B := by
  classical
  constructor
  · intro all B pB _ _ _
    exact (all B pB).trans (all (upper B) (by dsimp only [upper]; omega)).symm
  · intro compare n pn
    by_contra different
    obtain ⟨B, pB, sB, _, _, failure, prior⟩ := first_separation hp pn different
    have below := below_of_earlier_labels hp sB prior
    by_cases cover : F B
    · exact failure (closed P hp B pB sB cover below)
    · by_cases residual : Residual4 B
      · exact failure (compare B pB sB residual cover)
      · exact failure (outside_r4_step P hp B pB sB residual below)

private theorem bridge {P F : ℕ → Prop}
    (closed : StepOn F) (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ B, 0 < B → Sparse B → ResidualBand B → Q P B) ↔
      ∀ B, 0 < B → Sparse B → Residual4 B → ¬ F B → Q P B :=
  (constant_iff_band_labels hp).symm.trans (constant_iff_r4_except closed hp)

private theorem bounded_step (n : ℕ) : HasBoundedOrbit n ↔ HasBoundedOrbit (shortcutStep n) :=
  hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 1) (u := 0)
    (n := n) (r := shortcutStep n) (by simp)

/-- Boundedness needs to be compared only on the remaining R4 parents. -/
theorem noDivergentOrbit_iff_r4_except {F : ℕ → Prop} (closed : StepOn F) :
    NoDivergentOrbit ↔
      ∀ B, 0 < B → Sparse B → Residual4 B → ¬ F B → Q HasBoundedOrbit B :=
  noDivergentOrbit_iff_band_labels.trans (bridge closed bounded_step)

/-- The cycle test also restricts to the remaining R4 parents at the same rank. -/
theorem noNontrivialCycle_iff_r4_except {F : ℕ → Prop} (closed : StepOn F) :
    NoNontrivialCycle ↔
      ∀ B, 0 < B → Sparse B → Residual4 B → ¬ F B → Q BoundedOutsideOne B :=
  noNontrivialCycle_iff_band_labels.trans (bridge closed (fun n =>
    and_congr (bounded_step n)
      (not_congr (OneFamilyChainEndToEnd.reachesOne_shortcut_invariant n))))

#print axioms constant_iff_r4_except
#print axioms noDivergentOrbit_iff_r4_except
#print axioms noNontrivialCycle_iff_r4_except

end CollatzConjecture.OriginalSparseR4Components
