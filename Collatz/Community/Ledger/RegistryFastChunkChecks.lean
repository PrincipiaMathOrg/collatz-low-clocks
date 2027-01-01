import Collatz.Community.Ledger.RegistryChunkData
import Collatz.Community.Ledger.RegistryFastSignatures

namespace CollatzConjecture.RegistryFastChunkChecks
open RegistryChunkData RegistryFastSignatures RegistrySignatureAPI
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyPaperRequestBounds

def fastOK (i : ℕ) : Bool :=
  let rs:=decodeChunk (chunks[i]!)
  rs.all (fun r => witness r && bounded r) &&
    decide ((rs.filterMap tagged).mergeSort = expected i) &&
    decide (smallCounts rs=small[i]!)

private theorem congrFilter {α β : Type} (xs : List α) (f g : α → Option β)
    (agree : ∀ x ∈ xs, f x=g x) : xs.filterMap f=xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    rw [agree x (by simp),ih (fun y hy => agree y (List.mem_cons_of_mem _ hy))]

private theorem validList (rs : List RequestRay)
    (h : rs.all (fun r => witness r && bounded r)=true) :
    rs.all valid=true ∧ rs.filterMap tag=rs.filterMap tagged := by
  have pairs (r : RequestRay) (mem : r ∈ rs) :
      witness r=true ∧ bounded r=true :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp h r mem)
  refine ⟨List.all_eq_true.mpr (fun r mem =>
    (valid_eq (pairs r mem).1).trans (pairs r mem).2),?_⟩
  exact congrFilter rs tag tagged (fun r mem => tag_eq (pairs r mem).1)

theorem sound {i : ℕ} (h : fastOK i=true) : RegistryChunkData.chunkOK i=true := by
  let rs:=decodeChunk (chunks[i]!)
  change (((rs.all (fun r => witness r && bounded r) && _) && _)=true) at h
  obtain ⟨both,smallOK⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨witnesses,sortOK⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨v,t⟩ := validList rs witnesses
  change ((rs.all valid && decide ((rs.filterMap tag).mergeSort=expected i)) &&
    decide (smallCounts rs=small[i]!))=true
  rw [t,v]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,sortOK⟩,smallOK⟩

end CollatzConjecture.RegistryFastChunkChecks
