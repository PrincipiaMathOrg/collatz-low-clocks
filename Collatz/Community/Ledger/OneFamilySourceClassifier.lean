import Collatz.Community.Ledger.OneFamilySparse14567Bind
import Collatz.Community.Ledger.OneFamilySourceCandidate

namespace CollatzConjecture.OneFamilySourceClassifier
open TriplingMersenneSupport
open TriplingOneFamilySparseRequests (RequestRay)
open OneFamilySparse14567Incidence (requestRows)
open OneFamilySparse14567Pure (unpack)

def asRow (r : RequestRay) : OneFamilySparse14567Pure.Row :=
  ⟨r.sourceBase,r.sourceStride,r.parentBase,r.parentStride⟩
def asRequest (r : OneFamilySparse14567Pure.Row) : RequestRay :=
  ⟨r.sourceBase,r.sourceStride,r.parentBase,r.parentStride⟩

private theorem rows (n prev bits : ℕ) :
    (requestRows n prev bits).map asRow = OneFamilySparse14567Pure.readRows n prev bits :=
  OneFamilySparse14567Incidence.map_requestRows n prev bits

theorem actual (p : OneFamilySparse14567Pure.Row → Bool)
    (base : initialRequests.all (p ∘ asRow)=true)
    (blocks : ∀ i : Fin 295, OneFamilySourceCandidate.verify p i.val=true) :
    paperRequests.all (p ∘ asRow)=true := by
  let test := fun r : ℕ × ℕ × String => (requestRows r.1 r.2.1 (unpack r.2.2)).all (p ∘ asRow)
  have len : chunks.length=295 := by decide +kernel
  have pass : chunks.all test=true := by
    apply List.all_eq_true.mpr
    intro block mem
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp mem
    have ok := blocks ⟨i,by simpa only [len] using hi⟩
    change OneFamilySourceCandidate.verify p i=true at ok
    unfold OneFamilySourceCandidate.verify at ok
    rw [←show chunks=OneFamilySparse14567Pure.chunks from rfl,getElem!_pos _ i hi,e] at ok
    change (requestRows block.1 block.2.1 (unpack block.2.2)).all (p ∘ asRow)=true
    rw [←List.all_map,rows]
    exact ok
  change (initialRequests ++ chunks.flatMap
    (fun r => requestRows r.1 r.2.1 (unpack r.2.2))).all (p ∘ asRow)=true
  rw [List.all_append,List.all_flatMap]
  exact Bool.and_eq_true_iff.mpr ⟨base,pass⟩

end CollatzConjecture.OneFamilySourceClassifier
