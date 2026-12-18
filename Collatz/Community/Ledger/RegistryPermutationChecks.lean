import Collatz.Community.Ledger.RegistryFastChunkChecks

/-! Verify a chunk by comparing multiplicities directly. Sortedness of the short
destination list and uniqueness of a sorted permutation recover the original check. -/
namespace CollatzConjecture.RegistryPermutationChecks
open RegistryFastSignatures RegistryFastChunkChecks RegistryChunkData
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds

private theorem sorted_eq {xs ys : List ℕ} (perm : xs.Perm ys) (ord : ys.Pairwise (·≤·)) :
    xs.mergeSort=ys := by
  let le : ℕ → ℕ → Bool := fun a b => decide (a≤b)
  have tr (a b c : ℕ) (p : le a b) (q : le b c) : le a c :=
    decide_eq_true ((of_decide_eq_true p).trans (of_decide_eq_true q))
  have tot (a b : ℕ) : le a b || le b a := by
    rcases Nat.le_total a b with h | h <;> simp [le,h]
  have sx : (xs.mergeSort le).Pairwise (·≤·) := by
    simpa [le] using List.pairwise_mergeSort (le:=le) tr tot xs
  exact List.Perm.eq_of_pairwise (le:=fun a b : ℕ => a≤b)
    (fun _ _ _ _ h k => Nat.le_antisymm h k) sx ord ((List.mergeSort_perm xs le).trans perm)

def cert (i : ℕ) (rs : List RequestRay) : Bool :=
  rs.all (fun r => witness r && bounded r) &&
  (rs.filterMap tagged).isPerm (expected i) &&
  decide ((expected i).Pairwise (fun a b => a≤b)) &&
  decide (smallCounts rs=small[i]!)

theorem cert_sound {i : ℕ} (h : cert i (decodeChunk (chunks[i]!))=true) :
    RegistryChunkData.chunkOK i=true := by
  let rs:=decodeChunk (chunks[i]!)
  have split : ((rs.all (fun r=>witness r && bounded r)=true ∧
    (rs.filterMap tagged).isPerm (expected i)=true) ∧
    (expected i).Pairwise (fun a b=>a≤b)) ∧ smallCounts rs=small[i]! := by
    simpa only [cert,Bool.and_eq_true,decide_eq_true_eq] using h
  rcases split with ⟨⟨⟨valid,perm⟩,ord⟩,counts⟩
  apply RegistryFastChunkChecks.sound
  change ((rs.all (fun r=>witness r && bounded r) &&
    decide ((rs.filterMap tagged).mergeSort = expected i)) && decide (smallCounts rs=small[i]!))=true
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨valid,decide_eq_true (sorted_eq (List.isPerm_iff.mp perm) ord)⟩,decide_eq_true counts⟩

end CollatzConjecture.RegistryPermutationChecks
