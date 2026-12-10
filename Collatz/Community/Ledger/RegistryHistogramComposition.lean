import Collatz.Community.Ledger.RegistryRunAggregation
import Collatz.Community.Ledger.RegistryFastSignatures

/-! Assemble canonical chunk checks without unfolding the complete physical registry in
proof search. The nonzero initial request is the first member of signature group zero. -/
namespace CollatzConjecture.RegistryHistogramComposition
open RegistrySignatureAPI RegistryChunkData RegistryRunAggregation RegistryWeightTable
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyPaperRequestBounds
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def rowsAt (i : ℕ) := decodeChunk (chunks[i]!)
abbrev Checked := ∀ i, i<295 → RegistryChunkData.chunkOK i=true

private theorem flatIndex {α β : Type} [Inhabited α] (xs : List α) (f : α → List β) :
    (List.range xs.length).flatMap (fun i => f (xs[i]!))=xs.flatMap f := by
  have idxs : (List.range xs.length).map (fun i => xs[i]!)=xs := by
    apply List.ext_getElem
    · simp
    · intro i h s
      simp [List.getElem?_eq_getElem s]
  calc
    _ = ((List.range xs.length).map (fun i => xs[i]!)).flatMap f := by
      rw [List.flatMap_map] <;> rfl
    _ = _ := congrArg (fun x : List α => x.flatMap f) idxs

private theorem chunks_length : chunks.length=295 := by decide +kernel

theorem physical_tail : paperRequests.tail = mersenneRay::(List.range 295).flatMap rowsAt := by
  have base : paperRequests.tail=mersenneRay::chunks.flatMap decodeChunk := rfl
  have idx := flatIndex chunks decodeChunk
  rw [chunks_length] at idx
  exact base.trans (congrArg (fun rs => mersenneRay::rs) idx.symm)

attribute [local irreducible] paperRequests chunks

private theorem chunkFacts (ck : Checked) (i : ℕ) (hi : i<295) :
    (rowsAt i).all valid=true ∧
    ((rowsAt i).filterMap tag).mergeSort=expected i ∧
    smallCounts (rowsAt i)=small[i]! := by
  have h := ck i hi
  change (((rowsAt i).all valid && decide (((rowsAt i).filterMap tag).mergeSort=expected i)) &&
    decide (smallCounts (rowsAt i)=small[i]!))=true at h
  obtain ⟨sub,sm⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨val,sort⟩ := Bool.and_eq_true_iff.mp sub
  exact ⟨val,of_decide_eq_true sort,of_decide_eq_true sm⟩

private theorem permFlat {α β : Type} (xs : List α) (f g : α → List β)
    (h : ∀ x ∈ xs, (f x).Perm (g x)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (h x (by simp)).append (ih (fun z hz => h z (by simp [hz])))

theorem histogram_of_checked (ck : Checked) : (paperRequests.tail.filterMap tag).Perm expanded := by
  have each (i : ℕ) (hi : i<295) : ((rowsAt i).filterMap tag).Perm ((chunkRuns i).flatMap emit) := by
    rw [emit_chunk,←(chunkFacts ck i hi).2.1]
    exact (List.mergeSort_perm _ _).symm
  have family := permFlat (List.range 295)
    (fun i => (rowsAt i).filterMap tag) (fun i => (chunkRuns i).flatMap emit)
    (fun i mem => each i (List.mem_range.mp mem))
  have tail : (((List.range 295).flatMap rowsAt).filterMap tag).Perm
      (((List.range 295).flatMap chunkRuns).flatMap emit) := by
    rw [List.filterMap_flatMap,List.flatMap_assoc]
    exact family
  have initial : tag mersenneRay=some (lookupTag 0) := RegistryFastSignatures.initial_tag
  rw [physical_tail,List.filterMap_cons,initial]
  exact (tail.cons (lookupTag 0)).trans regroup

theorem valid_of_checked (ck : Checked) {r : RequestRay} (hr : r ∈ paperRequests.tail) :
    valid r=true := by
  rw [physical_tail] at hr
  rcases List.mem_cons.mp hr with first | more
  · subst r
    exact RegistryFastSignatures.initial_valid
  · obtain ⟨i,mem,hi⟩ := List.mem_flatMap.mp more
    exact List.all_eq_true.mp (chunkFacts ck i (List.mem_range.mp mem)).1 r hi

private theorem small_coord (rs : List RequestRay) (L : ℕ) (hi : L<22) :
    (smallCounts rs)[L]! = (rs.map fun r => candidate r L).sum := by
  have hs : L < (smallCounts rs).length := by simpa [smallCounts] using hi
  rw [getElem!_pos _ L hs]
  simp [smallCounts]

private theorem flat_sum {α β : Type} (xs : List α) (f : α → List β) (g : β → ℕ) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

def smallTotal (L : ℕ) :=
  candidate mersenneRay L + ((List.range 295).map fun i => (small[i]!)[L]!).sum

private theorem combine_sum {α β : Type} (src : List α) (head : α) (ids : List β)
    (ray : β → List α) (charge : α → ℕ) (census : β → ℕ)
    (shape : src=head::ids.flatMap ray)
    (each : ∀ i ∈ ids, ((ray i).map charge).sum=census i) :
    (src.map charge).sum=charge head+(ids.map census).sum := by
  rw [shape,List.map_cons,List.sum_cons,flat_sum]
  exact congrArg (fun n => charge head+n) (congrArg List.sum (List.map_congr_left each))

theorem small_of_checked (ck : Checked) (L : ℕ) (hi : L<22) :
    (paperRequests.tail.map fun r => candidate r L).sum = smallTotal L := by
  apply combine_sum paperRequests.tail mersenneRay (List.range 295) rowsAt
    (fun r=>candidate r L) (fun i=>(small[i]!)[L]!) physical_tail
  intro i mem
  have eqn := (chunkFacts ck i (List.mem_range.mp mem)).2.2
  exact (small_coord (rowsAt i) L hi).symm.trans
    (congrArg (fun xs : List ℕ => xs[L]!) eqn)

theorem small20 : smallTotal 20=1584 := by decide +kernel
theorem small21 : smallTotal 21=3345 := by decide +kernel

end CollatzConjecture.RegistryHistogramComposition
