import Collatz.Community.Ledger.OneFamilySparseMaximumIssuers
namespace CollatzConjecture.OneFamilyRecordSiblingCollar
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport

open OneFamilySparseDeadCylinder (rawCheck outside_of_all)
open OneFamilySparseMaximumIssuers (C18717 C18808)
open private row move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private sibling18717 sibling18808 from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

/-- Four complete, positive residue classes on the physical buyer axis. -/
def rateCheck (r : RequestRay) : Bool :=
  rawCheck 56262250 95551488 r && rawCheck 44318458 107495424 r &&
    rawCheck 488898154 1146617856 r && rawCheck 11140858 11943936 r

def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all rateCheck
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
    (gg.flatten.flatMap readChunk).all rateCheck = gg.all passGroup := by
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

private theorem joined (xs : List RequestRay) (gg : List (List PackedChunk)) (heads : xs.all rateCheck = true)
    (all_groups : gg.all passGroup = true) :
    (xs ++ gg.flatten.flatMap readChunk).all rateCheck = true := by
  rw [List.all_append,join,heads,all_groups]; rfl

theorem catalogue : paperRequests.all rateCheck = true :=
  (congrArg (fun xs : List RequestRay => xs.all rateCheck) original_numeric_rows).trans
    (joined initialRequests verifiedPackedGroups (by decide +kernel) all_groups)



theorem outside (j : ℕ) :
    ¬ S (56262250 + 95551488*j) ∧ ¬ S (44318458 + 107495424*j) ∧
    ¬ S (488898154 + 1146617856*j) ∧ ¬ S (11140858 + 11943936*j) := by
  have checks (r : RequestRay) (mem : r ∈ paperRequests) := List.all_eq_true.mp catalogue r mem
  have parts (r : RequestRay) (mem : r ∈ paperRequests) :
      ((rawCheck 56262250 95551488 r = true ∧ rawCheck 44318458 107495424 r = true) ∧
       rawCheck 488898154 1146617856 r = true) ∧ rawCheck 11140858 11943936 r = true := by
    simpa only [rateCheck, Bool.and_eq_true] using checks r mem
  exact ⟨outside_of_all (List.all_eq_true.mpr (fun r mem => (parts r mem).1.1.1)) j,
    outside_of_all (List.all_eq_true.mpr (fun r mem => (parts r mem).1.1.2)) j,
    outside_of_all (List.all_eq_true.mpr (fun r mem => (parts r mem).1.2)) j,
    outside_of_all (List.all_eq_true.mpr (fun r mem => (parts r mem).2)) j⟩

def Top (m : ℕ) : Prop := ∃ t : ℕ, m = 113994523+107495424*t ∨ m = 1661904667+1289945088*t

theorem gaps {m : ℕ} (row : Top m) : ¬S (288*m+10) ∧ ¬S (288*m+154) := by
  obtain ⟨t,h|h⟩ := row
  · subst m
    constructor
    · rw [show 288*(113994523+107495424*t)+10=56262250+95551488*(343+324*t) by omega]
      exact (outside (343+324*t)).1
    · rw [show 288*(113994523+107495424*t)+154=44318458+107495424*(305+288*t) by omega]
      exact (outside (305+288*t)).2.1
  · subst m
    constructor
    · rw [show 288*(1661904667+1289945088*t)+10=488898154+1146617856*(417+324*t) by omega]
      exact (outside (417+324*t)).2.2.1
    · rw [show 288*(1661904667+1289945088*t)+154=11140858+11943936*(40072+31104*t) by omega]
      exact (outside (40072+31104*t)).2.2.2

/-- Every Sparse buyer up to the sibling lies at its exact price or at least
432 lower on the buyer axis. -/
theorem gap {m b : ℕ} (row : Top m) (sp : S b) (limit : b ≤ 288*m+298) :
    b + 134 ≤ 288*m ∨ b = 288*m+298 := by
  have profile := sparse_profile sp
  have ⟨n10,n154⟩ := gaps row
  by_cases h : b = 288*m+10
  · exact False.elim (n10 (h ▸ sp))
  by_cases h : b = 288*m+154
  · exact False.elim (n154 (h ▸ sp))
  omega

theorem equality_iff {m b : ℕ} (row : Top m) (sp : S b) (limit : b ≤ 288*m+298) :
    b = 288*m+298 ↔ 288*m < b := by
  rcases gap row sp limit with h|h <;> omega

private theorem survives {m : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (diff : ¬(P m ↔ P 1)) (minimum : ∀ y, 0 < y → y < m → (P y ↔ P 1)) :
    drops m (Nat.size m) m = false := by
  cases h : drops m (Nat.size m) m with
  | false => rfl
  | true =>
    obtain ⟨y, py, lt, hit⟩ := drops_sound inv _ _ _ h
    exact (diff (hit.trans (minimum y py lt))).elim

private theorem sibling {m : ℕ} {P : ℕ → Prop} (top : Top m)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (live : drops m (Nat.size m) m = false) :
    S (288*m+298) ∧ (P (288*m+298) ↔ P m) := by
  obtain ⟨t,h|h⟩ := top
  · subst m
    rw [show 288*(113994523+107495424*t)+298=32830422922+30958682112*t by omega]
    constructor
    · change S (parent C18717 t)
      exact sparse_of_request sibling18717 (by decide) (by dsimp [parent,C18717]; omega) live
    · exact move inv ((row 32830422922 30958682112 10 288548639 272097792 t (by decide) (by decide +kernel)).trans
        (row 113994523 107495424 5 288548639 272097792 t (by decide) (by decide +kernel)).symm)
  · subst m
    rw [show 288*(1661904667+1289945088*t)+298=478628544394+371504185344*t by omega]
    constructor
    · change S (parent C18808 t)
      exact sparse_of_request sibling18808 (by decide) (by dsimp [parent,C18808]; omega) live
    · exact move inv ((row 478628544394 371504185344 10 4206696191 3265173504 t (by decide) (by decide +kernel)).trans
        (row 1661904667 1289945088 5 4206696191 3265173504 t (by decide) (by decide +kernel)).symm)

/-- With a least opposite source and an ordinary upper representative below it,
the sibling is live and fails Q. The first failed Sparse price is therefore
the sibling or at most its price minus 432. -/
theorem first {m b : ℕ} {P : ℕ → Prop} (top : Top m)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (diff : ¬(P m ↔ P 1))
    (minimum : ∀ y, 0 < y → y < m → (P y ↔ P 1))
    (smallUpper : ∃ y, 0 < y ∧ y < m ∧ (P (9*(288*m+298)-1) ↔ P y))
    (sp : S b) (earlier : ∀ c, 0 < c → S c → c < b → Q P c) :
    S (288*m+298) ∧ ¬Q P (288*m+298) ∧ b ≤ 288*m+298 ∧
    (b + 134 ≤ 288*m ∨ b = 288*m+298) ∧ (b = 288*m+298 ↔ 288*m < b) := by
  obtain ⟨sc, lower⟩ := sibling top inv (survives inv diff minimum)
  obtain ⟨y, pos, smaller, upper⟩ := smallUpper
  have bad : ¬Q P (288*m+298) := fun q =>
    diff (lower.symm.trans (q.trans (upper.trans (minimum y pos smaller))))
  have limit : b ≤ 288*m+298 := le_of_not_gt (fun h => bad (earlier _ (by omega) sc h))
  exact ⟨sc,bad,limit,gap top sp limit,equality_iff top sp limit⟩

#print axioms catalogue
#print axioms outside
#print axioms gaps
#print axioms gap
#print axioms equality_iff
#print axioms first
end CollatzConjecture.OneFamilyRecordSiblingCollar
