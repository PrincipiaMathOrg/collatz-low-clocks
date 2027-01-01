import Collatz.Community.Ledger.OneFamilySparseSixTritPorts
namespace CollatzConjecture.OneFamilySparseSixTrit
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd
def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all checkRow
def passGroup (g : List PackedChunk) := g.all chunkPass
theorem prepend {p : PackedChunk} {ps : List PackedChunk} (ok : chunkPass p = true) (tail : passGroup ps = true) :
    passGroup (p::ps)=true := Bool.and_eq_true_iff.mpr ⟨ok,tail⟩
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000

private theorem rows00 : passGroup numericGroup00 = true := by
  unfold numericGroup00
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

private theorem rows01 : passGroup numericGroup01 = true := by
  unfold numericGroup01
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

private theorem rows02 : passGroup numericGroup02 = true := by
  unfold numericGroup02
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

private theorem rows03 : passGroup numericGroup03 = true := by
  unfold numericGroup03
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

private theorem rows04 : passGroup numericGroup04 = true := by
  unfold numericGroup04
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

private theorem rows05 : passGroup numericGroup05 = true := by
  unfold numericGroup05
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

private theorem rows06 : passGroup numericGroup06 = true := by
  unfold numericGroup06
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

private theorem rows07 : passGroup numericGroup07 = true := by
  unfold numericGroup07
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

private theorem rows08 : passGroup numericGroup08 = true := by
  unfold numericGroup08
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

private theorem rows09 : passGroup numericGroup09 = true := by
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
    (gg.flatten.flatMap readChunk).all checkRow = gg.all passGroup := by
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

private theorem joined (xs : List RequestRay) (gg : List (List PackedChunk)) (heads : xs.all checkRow = true)
    (all_groups : gg.all passGroup = true) :
    (xs ++ gg.flatten.flatMap readChunk).all checkRow = true := by
  rw [List.all_append,join,heads,all_groups]; rfl

theorem catalogue : paperRequests.all checkRow = true :=
  (congrArg (fun xs : List RequestRay => xs.all checkRow) original_numeric_rows).trans
    (joined initialRequests verifiedPackedGroups (by decide +kernel) all_groups)
theorem original_row2861 (j : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P (490612975498+626913312768*j)) : Q P (490612975498+626913312768*j) := by
  let u:=3+4*j
  have buyer : (20427990922+156728328192*u)=(490612975498+626913312768*j) := by dsimp [u];ring
  have issuer : (47287015+362797056*u)=(1135678183+1451188224*j) := by dsimp [u];ring
  have held : S (20427990922+156728328192*u) → drops (47287015+362797056*u) (Nat.size (47287015+362797056*u)) (47287015+362797056*u)=false := by rw [buyer,issuer];exact source_row2861 catalogue j
  have old : TriplingAgreementBelowWith V P (20427990922+156728328192*u) := by rw [buyer];exact below
  have h:=row2861_of_source u held inv old
  rwa [buyer] at h
#print axioms original_row2861
theorem original_row1449 (j : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P (1329661208458+5642219814912*j)) : Q P (1329661208458+5642219814912*j) := by
  let u:=7+32*j
  have buyer : (95425623946+176319369216*u)=(1329661208458+5642219814912*j) := by dsimp [u];ring
  have issuer : (196349019+362797056*u)=(2735928411+11609505792*j) := by dsimp [u];ring
  have held : S (95425623946+176319369216*u) → drops (196349019+362797056*u) (Nat.size (196349019+362797056*u)) (196349019+362797056*u)=false := by rw [buyer,issuer];exact source_row1449 catalogue j
  have old : TriplingAgreementBelowWith V P (95425623946+176319369216*u) := by rw [buyer];exact below
  have h:=row1449_of_source u held inv old
  rwa [buyer] at h
#print axioms original_row1449
theorem original_row4990 (j : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P (643641909130+8463329722368*j)) : Q P (643641909130+8463329722368*j) := by
  let u:=4+64*j
  have buyer : (114683801482+132239526912*u)=(643641909130+8463329722368*j) := by dsimp [u];ring
  have issuer : (314633199+362797056*u)=(1765821423+23219011584*j) := by dsimp [u];ring
  have held : S (114683801482+132239526912*u) → drops (314633199+362797056*u) (Nat.size (314633199+362797056*u)) (314633199+362797056*u)=false := by rw [buyer,issuer];exact source_row4990 catalogue j
  have old : TriplingAgreementBelowWith V P (114683801482+132239526912*u) := by rw [buyer];exact below
  have h:=row4990_of_source u held inv old
  rwa [buyer] at h
#print axioms original_row4990
#print axioms catalogue
end CollatzConjecture.OneFamilySparseSixTrit
