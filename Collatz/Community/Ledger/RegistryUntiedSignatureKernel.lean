import Collatz.Community.Ledger.RegistryUntiedSignature

/-! For a kernel replay, use insertion into these short decoded chunks.
The comparison proves the same mathematical permutation without requiring
the executable merge-sort implementation to reduce in the kernel. -/
namespace CollatzConjecture.RegistryUntiedSignatureKernel

open TriplingOneFamilySparseRequests TriplingMersenneSupport
open RegistryFastSignatures RegistryRunAggregation RegistryHistogramComposition
open RegistryUntiedSignature (keep keepFast keep_eq initial regroup)
open private permFlat from Collatz.Community.Ledger.RegistryHistogramComposition

attribute [local irreducible] paperRequests

def insert (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::insert x ys

def sort : List ℕ → List ℕ
  | [] => []
  | x::xs => insert x (sort xs)

private theorem insert_perm (x : ℕ) (xs : List ℕ) : (insert x xs).Perm (x::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insert
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private theorem sort_perm (xs : List ℕ) : (sort xs).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact (insert_perm x (sort xs)).trans (ih.cons x)

def test (i : ℕ) : Bool :=
  let rs := rowsAt i
  rs.all witness && decide (sort (rs.filterMap keepFast) =
    (RegistryUntiedSignatureData.chunkRuns i).flatMap emit)

theorem test_perm {i : ℕ} (h : test i=true) :
    ((rowsAt i).filterMap keep).Perm ((RegistryUntiedSignatureData.chunkRuns i).flatMap emit) := by
  obtain ⟨pass,eq⟩ := Bool.and_eq_true_iff.mp h
  have same : (rowsAt i).filterMap keep=(rowsAt i).filterMap keepFast :=
    List.filterMap_congr (fun r hr => keep_eq (List.all_eq_true.mp pass r hr))
  rw [same,←of_decide_eq_true eq]
  exact (sort_perm _).symm

private theorem combine (rs : List RequestRay) (shape : rs = mersenneRay::(List.range 295).flatMap rowsAt)
    (checks : ∀ i < 295, test i=true) :
    (rs.filterMap keep).Perm (RegistryUntiedSignature.refRuns.flatMap emit) := by
  have parts := permFlat (List.range 295) (fun i => (rowsAt i).filterMap keep)
    (fun i => (RegistryUntiedSignatureData.chunkRuns i).flatMap emit)
    (fun i hi => test_perm (checks i (List.mem_range.mp hi)))
  rw [shape,List.filterMap_cons,initial,List.filterMap_flatMap]
  apply List.Perm.trans parts
  simpa only [RegistryUntiedSignature.allRuns,RegistryUntiedSignatureData.allRuns,List.flatMap_assoc] using RegistryUntiedSignature.regroup

theorem registry_perm (checks : ∀ i < 295, test i=true) :
    (paperRequests.tail.filterMap keep).Perm (RegistryUntiedSignature.refRuns.flatMap emit) :=
  combine _ physical_tail checks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem first_check : test 0=true := by decide +kernel

#print axioms registry_perm
end CollatzConjecture.RegistryUntiedSignatureKernel
