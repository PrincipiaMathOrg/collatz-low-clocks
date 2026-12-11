import Collatz.Community.Ledger.OneFamilySparseIndexedCore
import Collatz.Community.Ledger.TriplingMersenneSupport
import Collatz.Community.Ledger.OneFamilyReduction

/-! Index-only request tables for the concrete paper source rule.

`canon c` is the canonical paper request of index `c` in
`TriplingMersenneSupport.paperRequests`, decoded by the canonical private Huffman
decoder (nothing copied). A table `tabOf idx` reads canonical indices from a
literal list, so it contains only transports of canonical paper requests
(`tabOf_paper`, structural). `row_of_atRow` turns the landed checker's
`OneFamilySparseIndexedTree.AtRow` on such a table into
`OneFamilyPaperSourceAdapter.PaperRow P r h` (unfolded; no adapter import). -/

namespace CollatzConjecture.OneFamilyPaperCanon
open OneFamilyReduction OneFamilySparseIndexedChecker
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport

def toReqL (q : TriplingOneFamilySparseRequests.RequestRay) : Request :=
  ⟨q.sourceBase, q.sourceStride, q.parentBase, q.parentStride⟩

/-- The canonical paper request of index `c`. -/
def canon (c : ℕ) : Option Request :=
  if c < 2 then (TriplingMersenneSupport.initialRequests.map toReqL)[c]?
  else
    match TriplingMersenneSupport.chunks[(c - 2) / 64]? with
    | none => none
    | some ch => ((readRows ch.1 ch.2.1 (unpack ch.2.2)).map toReqL)[(c - 2) % 64]?

theorem canon_sound {c : ℕ} {e : Request} (h : canon c = some e) :
    ∃ q ∈ TriplingMersenneSupport.paperRequests, toReqL q = e := by
  unfold canon at h
  split at h
  · obtain ⟨q, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    refine ⟨q, ?_, eq⟩
    show q ∈ TriplingMersenneSupport.initialRequests ++ _
    exact List.mem_append_left _ mem
  · split at h
    · cases h
    · rename_i ch hch
      obtain ⟨q, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      refine ⟨q, ?_, eq⟩
      show q ∈ TriplingMersenneSupport.initialRequests ++
        TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨ch, List.mem_of_getElem? hch, mem⟩)

/-- The table reading canonical indices from `idx`. -/
def tabOf (idx : List ℕ) : RequestTable := fun i => (idx[i]?).bind canon

theorem tabOf_paper (idx : List ℕ) : ∀ i e, tabOf idx i = some e →
    ∃ q ∈ TriplingMersenneSupport.paperRequests, toReqL q = e := by
  intro i e h
  unfold tabOf at h
  cases hp : idx[i]? with
  | none => rw [hp] at h; cases h
  | some c =>
    rw [hp] at h
    exact canon_sound h

/-- From the landed checker's row on `tabOf idx` to the paper row (unfolded `PaperRow`). -/
theorem row_of_atRow {P : ℕ → Prop} {idx : List ℕ} {r h : ℕ}
    (a : OneFamilySparseIndexedTree.AtRow P (tabOf idx) r h) (j : ℕ)
    (hyp : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t,
      TriplingOneFamilySparseRequests.source q t = 4*(r+h*j)+3 →
        TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) :
    Smaller P (4*(r+h*j)+3) := by
  apply a j
  intro i e he t hs
  obtain ⟨q, mem, rfl⟩ := tabOf_paper idx i e he
  exact hyp q mem t hs

#print axioms canon_sound
#print axioms tabOf_paper
#print axioms row_of_atRow
end CollatzConjecture.OneFamilyPaperCanon
