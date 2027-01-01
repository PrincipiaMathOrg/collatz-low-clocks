import Collatz.Community.Ledger.TriplingPaperPackedTable

namespace CollatzConjecture.OneFamilyR15484SourceCensus
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

def rowOwn : RequestRay := ⟨1990639, 995328, 17005978, 8503056⟩
def rowZero : RequestRay := ⟨615, 576, 154, 144⟩

def allowed (r : RequestRay) : Bool :=
  let g := Nat.gcd 8707129344 r.parentStride
  decide (8707129210 % g ≠ r.parentBase % g ∨ r = rowOwn ∨ r = rowZero)

def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all allowed
def passGroup (g : List PackedChunk) := g.all chunkPass

theorem prepend {p : PackedChunk} {ps : List PackedChunk}
    (ok : chunkPass p = true) (tail : passGroup ps = true) : passGroup (p::ps)=true :=
  Bool.and_eq_true_iff.mpr ⟨ok,tail⟩

set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
theorem rows00 : passGroup numericGroup00 = true := by
  unfold numericGroup00
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows01 : passGroup numericGroup01 = true := by
  unfold numericGroup01
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows02 : passGroup numericGroup02 = true := by
  unfold numericGroup02
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows03 : passGroup numericGroup03 = true := by
  unfold numericGroup03
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows04 : passGroup numericGroup04 = true := by
  unfold numericGroup04
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows05 : passGroup numericGroup05 = true := by
  unfold numericGroup05
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows06 : passGroup numericGroup06 = true := by
  unfold numericGroup06
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows07 : passGroup numericGroup07 = true := by
  unfold numericGroup07
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows08 : passGroup numericGroup08 = true := by
  unfold numericGroup08
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows09 : passGroup numericGroup09 = true := by
  unfold numericGroup09
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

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

/-- Classify *all* genuine issuers at every address in the purchased family. -/
theorem owners {r : RequestRay} (mem : r ∈ paperRequests) {w t : ℕ}
    (h : parent r t = 8707129210 + 8707129344*w) : r = rowOwn ∨ r = rowZero := by
  have ok := List.all_eq_true.mp catalogue r mem
  unfold allowed at ok
  simp only [decide_eq_true_eq] at ok
  apply ok.resolve_left
  apply not_not_intro
  let g := Nat.gcd 8707129344 r.parentStride
  have reduce (a d n : ℕ) (hd : g ∣ d) : (a+d*n)%g = a%g := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd n),Nat.add_zero,Nat.mod_mod]
  change 8707129210 % g = r.parentBase % g
  have hm := congrArg (fun n : ℕ => n%g) h
  change (r.parentBase+r.parentStride*t)%g = (8707129210+8707129344*w)%g at hm
  rw [reduce _ _ _ (Nat.gcd_dvd_right _ _), reduce _ _ _ (Nat.gcd_dvd_left _ _)] at hm
  exact hm.symm

end CollatzConjecture.OneFamilyR15484SourceCensus
