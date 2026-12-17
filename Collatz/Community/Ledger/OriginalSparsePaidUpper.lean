import Collatz.Community.Ledger.OriginalSparseComponentSeparation
import Collatz.Ledger.ShortcutRepresentatives

/-!
An exact paid upper predecessor and a lower path to 1 close the original sparse
comparison. A cover of this form may be removed from the boundedness test,
using the original `Below` at the first separating parent.
-/

namespace CollatzConjecture.OriginalSparsePaidUpper

open Function TriplingOneFamilySparseRequests
open OriginalSparseFirstFailure (Sparse upper)
open OriginalSparseComponentSeparation (below_of_earlier_labels first_separation)
open TriplingForwardBandResidual (ResidualBand)
open OneFamilyResidual (StepOn)

theorem stepOn_of_lower_one_and_paid_upper {F : ℕ → Prop}
    (paths : ∀ B, 0 < B → Sparse B → F B →
      (∃ j, shortcutStep^[j] B = 1) ∧
      (∃ y k, 0 < y ∧ 196609*y ≤ B ∧ shortcutStep^[k] y = upper B)) :
    StepOn F := by
  intro P hp B pB sB mem below
  obtain ⟨⟨j, lower⟩, y, k, py, fee, landed⟩ := paths B pB sB mem
  have low := TriplingR3NativeAdapter.labels hp j B
  have high := TriplingR3NativeAdapter.labels hp k y
  rw [lower] at low
  rw [landed] at high
  have rankB : OneFamilyChainEndToEnd.V B = B := rank_at_sparse sB
  have cash : 196609*y ≤ OneFamilyChainEndToEnd.V B := by
    rw [rankB]
    exact fee
  have paid := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds hp below py cash
  exact low.trans (high.symm.trans paid).symm

theorem noDivergentOrbit_iff_band_except {F : ℕ → Prop} (closed : StepOn F) :
    NoDivergentOrbit ↔
      ∀ B, 0 < B → Sparse B → ResidualBand B → ¬ F B → Q HasBoundedOrbit B := by
  constructor
  · intro all B pB sB band _
    exact OriginalSparseComponentSeparation.noDivergentOrbit_iff_band_labels.mp all B pB sB band
  · intro remaining n pn
    by_contra escapes
    have hstep (a : ℕ) : HasBoundedOrbit a ↔ HasBoundedOrbit (shortcutStep a) :=
      hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 1) (u := 0)
        (n := a) (r := shortcutStep a) (by simp)
    have oneBounded : HasBoundedOrbit 1 := by
      refine ⟨4, fun k => ?_⟩
      rcases iterate_one_mem k with eq | eq | eq <;> rw [eq] <;> decide
    have different : ¬ (HasBoundedOrbit n ↔ HasBoundedOrbit 1) :=
      fun same => escapes (same.mpr oneBounded)
    obtain ⟨B, pB, sB, band, _, fail, prior⟩ := first_separation hstep pn different
    apply fail
    by_cases mem : F B
    · exact closed _ hstep B pB sB mem (below_of_earlier_labels hstep sB prior)
    · exact remaining B pB sB band mem

theorem collatz_iff_band_except {F : ℕ → Prop} (closed : StepOn F) :
    (∀ n, 0 < n → ReachesOne n) ↔ StepOn (fun B => ResidualBand B ∧ ¬ F B) := by
  rw [TriplingForwardBandResidual.collatz_iff_band_residual]
  constructor
  · intro all P hp B pB sB mem below
    exact all P hp B pB sB mem.1 below
  · intro remaining P hp B pB sB band below
    by_cases mem : F B
    · exact closed P hp B pB sB mem below
    · exact remaining P hp B pB sB ⟨band, mem⟩ below

#print axioms stepOn_of_lower_one_and_paid_upper
#print axioms noDivergentOrbit_iff_band_except
#print axioms collatz_iff_band_except

end CollatzConjecture.OriginalSparsePaidUpper
