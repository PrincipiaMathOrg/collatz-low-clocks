import Collatz.Community.Ledger.OneFamilyRequestStrideRows

namespace CollatzConjecture.OneFamilyRequestStrideCensus
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
private theorem rows10 : passGroup numericGroup10 = true := by
  unfold numericGroup10
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows11 : passGroup numericGroup11 = true := by
  unfold numericGroup11
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows12 : passGroup numericGroup12 = true := by
  unfold numericGroup12
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows13 : passGroup numericGroup13 = true := by
  unfold numericGroup13
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows14 : passGroup numericGroup14 = true := by
  unfold numericGroup14
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows15 : passGroup numericGroup15 = true := by
  unfold numericGroup15
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows16 : passGroup numericGroup16 = true := by
  unfold numericGroup16
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows17 : passGroup numericGroup17 = true := by
  unfold numericGroup17
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows18 : passGroup numericGroup18 = true := by
  unfold numericGroup18
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

private theorem join (gg : List (List PackedChunk)) :
    (gg.flatten.flatMap readChunk).all allowed = gg.all passGroup := by
  induction gg with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatten_cons,List.flatMap_append,List.all_append,
      List.all_cons,ih,passGroup,List.all_flatMap]
    rfl

private theorem whole_cons (g : List PackedChunk) (gs : List (List PackedChunk))
    (head : passGroup g = true) (tail : gs.all passGroup = true) :
    (g::gs).all passGroup = true := Bool.and_eq_true_iff.mpr ⟨head,tail⟩

private theorem all_groups : verifiedPackedGroups.all passGroup = true := by
  unfold verifiedPackedGroups
  refine whole_cons numericGroup00 _ rows00 ?_
  refine whole_cons numericGroup01 _ rows01 ?_
  refine whole_cons numericGroup02 _ rows02 ?_
  refine whole_cons numericGroup03 _ rows03 ?_
  refine whole_cons numericGroup04 _ rows04 ?_
  refine whole_cons numericGroup05 _ rows05 ?_
  refine whole_cons numericGroup06 _ rows06 ?_
  refine whole_cons numericGroup07 _ rows07 ?_
  refine whole_cons numericGroup08 _ rows08 ?_
  refine whole_cons numericGroup09 _ rows09 ?_
  refine whole_cons numericGroup10 _ rows10 ?_
  refine whole_cons numericGroup11 _ rows11 ?_
  refine whole_cons numericGroup12 _ rows12 ?_
  refine whole_cons numericGroup13 _ rows13 ?_
  refine whole_cons numericGroup14 _ rows14 ?_
  refine whole_cons numericGroup15 _ rows15 ?_
  refine whole_cons numericGroup16 _ rows16 ?_
  refine whole_cons numericGroup17 _ rows17 ?_
  refine whole_cons numericGroup18 _ rows18 ?_
  rfl

private theorem joined (xs : List RequestRay) (gg : List (List PackedChunk)) (heads : xs.all allowed = true)
    (all_groups : gg.all passGroup = true) :
    (xs ++ gg.flatten.flatMap readChunk).all allowed = true := by
  rw [List.all_append,join,heads,all_groups]; rfl

private theorem catalogue : paperRequests.all allowed = true :=
  (congrArg (fun xs : List RequestRay => xs.all allowed) original_numeric_rows).trans
    (joined initialRequests verifiedPackedGroups (by decide +kernel) all_groups)

/-- A simultaneous decomposition and rate certificate for every original request. -/
theorem all_requests {r : RequestRay} (mem : r ∈ paperRequests) : Good r :=
  of_decide_eq_true (List.all_eq_true.mp catalogue r mem)

theorem smooth_strides {r : RequestRay} (mem : r ∈ paperRequests) :
    ∃ a b c d : ℕ, r.sourceStride = 2^a*3^b ∧ r.parentStride = 2^c*3^d :=
  ⟨_,_,_,_,(all_requests mem).1,(all_requests mem).2.1⟩

/-- The strict price bound holds at zero cofactor and throughout every whole ray. -/
theorem full_rate {r : RequestRay} (mem : r ∈ paperRequests) (t : ℕ) :
    27*source r t < 128*parent r t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,base,stride⟩ := all_requests mem
  unfold source parent
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right t stride)

end CollatzConjecture.OneFamilyRequestStrideCensus
