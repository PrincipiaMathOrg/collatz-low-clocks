import Collatz.Community.Ledger.ActualSparseIncidence

namespace CollatzConjecture.FirstIncidentSparsePivot

open OneFamilyComponentMinimum ActualSparseIncidence TriplingSparseRankedPivots
open TriplingRankedPivotCore (B U)
open TriplingMersenneSupport (S)
open ForcedSparsePivotPath

/-- Earlier sparse comparisons cannot touch a minimum above the sizes
of representatives for both of their endpoints. -/
theorem first_incident {m k : ℕ} (mn : ComponentMin m) (sp : S (B k))
    (small : B k < m) (near : 4 * B k ≤ m + 576)
    (hit : OneFamilyComponentMinimum.Joined m (U k)) : SparsePivot k := by
  refine ⟨sp, ?_⟩
  intro path
  have prior : TriplingSparsePivotWallet.Prior (OneFamilyComponentMinimum.Joined m) k := by
    intro j lt _
    have cap : ¬ Incident m (B j) := by
      intro h
      have hj := pivot_price mn h
      unfold B at near hj
      omega
    exact iff_of_false (fun h => cap (Or.inl h)) (fun h => cap (Or.inr h))
  have low := (sparse_label (joined_step m) prior path).mpr hit
  exact (mn _ (by unfold B; omega) low).not_gt small

/-- In particular a minimum issuing the row-zero comparison forces its
own true pivot. No other pivot can be assigned to that request. -/
theorem row_zero {m c : ℕ} (mn : ComponentMin m) (rq : Request m c)
    (eq : m = 4 * c - 1) :
    ∃ k, c = B k ∧ SparsePivot k ∧ ∀ j, OnPath c j → B j = c := by
  have sp := (request_bounds mn rq).1
  obtain ⟨k, rfl⟩ : ∃ k, c = B k := ⟨_, TriplingSparsePivotWallet.sparse_index sp⟩
  have pos : 0 < B k := by unfold B; omega
  have hit : OneFamilyComponentMinimum.Joined m (U k) := by
    rw [eq]
    exact ⟨2, 0, upper_rep pos⟩
  have pk := first_incident mn sp (by omega) (by omega) hit
  exact ⟨k, rfl, pk, fun j h => congrArg B (self_only pk h).symm⟩

/-- For distinct matched issuers the inverted pair cannot use row zero.
This conclusion requires only the individual source and path assertions. -/
theorem not_row_zero {m c p : ℕ} (mn : ComponentMin m) (rq : Request m c)
    (h : OnPath c p) (bad : 4 * B p ≤ m) : m ≠ 4 * c - 1 := by
  intro eq
  obtain ⟨_, _, _, own⟩ := row_zero mn rq eq
  rw [own p h] at bad
  have pos : 0 < c := by
    obtain ⟨r, mem, t, _, rfl⟩ := rq
    exact ((OneFamilyPaperRequestBounds.paper_ray_bounds r mem).2 t).1
  omega

#print axioms row_zero
#print axioms not_row_zero

end CollatzConjecture.FirstIncidentSparsePivot
