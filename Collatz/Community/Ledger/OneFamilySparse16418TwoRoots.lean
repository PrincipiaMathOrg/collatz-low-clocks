import Collatz.Community.Ledger.OneFamilySparse16418Only
import Collatz.Community.Ledger.OneFamilySparseSingleSurvivor

namespace CollatzConjecture.OneFamilySparse16418TwoRoots
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyChainEndToEnd OneFamilySparse16418Only
def checkRow (r : RequestRay) :=
  (accepts 2236762 2359296 r && accepts 9397306 37748736 r) &&
  OneFamilySparseSingleSurvivor.singleCheck 140437306 150994944 1650386746 r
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




private theorem leftTable : paperRequests.all (accepts 2236762 2359296)=true := by
  apply List.all_eq_true.mpr
  intro r member
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp catalogue r member)).1).1

private theorem rightTable : paperRequests.all (accepts 9397306 37748736)=true := by
  apply List.all_eq_true.mpr
  intro r member
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp catalogue r member)).1).2

theorem source15533 (j : ℕ) : S (2236762+2359296*j) → Actual (2236762+2359296*j) :=
  actual_of_table leftTable j

theorem source65259 (j : ℕ) : S (9397306+37748736*j) → Actual (9397306+37748736*j) :=
  actual_of_table rightTable j

theorem original15533 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (2236762+2359296*j))
    (pay : Actual (2236762+2359296*j) → Q P (2236762+2359296*j)) : Q P (2236762+2359296*j) :=
  reduction leftTable j (by omega) inv below pay

theorem original65259 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (9397306+37748736*j))
    (pay : Actual (9397306+37748736*j) → Q P (9397306+37748736*j)) : Q P (9397306+37748736*j) :=
  reduction rightTable j (by omega) inv below pay

/-- Original buyer on every raw v congruent to 5491349763981035 modulo 2^58. -/
theorem original790754366 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (790754366013269050+41505174165846491136*j)) :
    Q P (790754366013269050+41505174165846491136*j) := by
  let k := 20947836929+1099511627776*j
  have shift : 9397306+37748736*k = 790754366013269050+41505174165846491136*j := by
    dsimp [k]; ring
  rw [←shift] at below ⊢
  apply original65259 k inv below
  rw [shift]
  exact named_of_actual j inv

theorem original975259 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (140437306+150994944*j)) : Q P (140437306+150994944*j) := by
  apply OneFamilySparseSingleSurvivor.original (B:=140437306) (D:=150994944) (E:=1650386746)
      (lo:=164) (hi:=172) _ (by decide +kernel) j (by omega) inv below
  apply List.all_eq_true.mpr
  intro r member
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp catalogue r member)).2

#print axioms original975259
#print axioms catalogue
#print axioms source15533
#print axioms source65259
#print axioms original15533
#print axioms original65259
#print axioms original790754366
end CollatzConjecture.OneFamilySparse16418TwoRoots
