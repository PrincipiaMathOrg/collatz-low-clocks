import Collatz.Community.Ledger.OneFamilySparseMaximumIssuers
namespace CollatzConjecture.OneFamilySaturated4582Return
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilySparseDeadCylinder (rawCheck)
open private row move label from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
def owner : RequestRay := ⟨879855,497664,570146698,322486272⟩
def sibling : RequestRay := ⟨879855,497664,380097802,214990848⟩
def rateCheck (r : RequestRay) : Bool := decide (r=owner) || rawCheck 4110335197066 5283615080448 r
abbrev M (n : ℕ) := 2266246383+4076863488*n
abbrev C (n : ℕ) := 979018437898+1761205026816*n
abbrev D (n : ℕ) := 1468527656842+2641807540224*n
abbrev Y (n : ℕ) := 1531443589+2754990144*n

private def block := numericGroup04[7]'(by decide +kernel)
private theorem registered : sibling ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block, List.mem_flatten.mpr ⟨numericGroup04, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 4) (show verifiedPackedGroups[4]? = some numericGroup04 from rfl)
  · exact List.getElem_mem (n := 7) (by decide +kernel : 7 < numericGroup04.length)
  · exact List.mem_of_getElem? (i := 36) (by decide +kernel :
      (certifiedReader block.count block.start block.bits)[36]? = some sibling)
private theorem sibling_live (n : ℕ) (guard : drops (M n) (Nat.size (M n)) (M n) = false) : S (C n) := by
  let t := 4552+8192*n
  have eq : M n = 879855+497664*t := by dsimp [M,t]; omega
  rw [show C n = parent sibling t by dsimp [C,parent,sibling,t]; omega]
  rw [eq] at guard
  exact sparse_of_request (fuel := Nat.size) (r := sibling) (t := t) registered
    (by decide) (by dsimp [parent,sibling,t]; omega) guard

theorem contacts (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    (P (C n) ↔ P (M n)) ∧ (P (9*C n-1) ↔ P (Y n)) ∧ (Q P (D n) ↔ Q P (C n)) := by
  have ac := (row 979018437898 1761205026816 28 5814699878 10460353203 n (by decide) (by decide +kernel))
  have am := (row 2266246383 4076863488 24 5814699878 10460353203 n (by decide) (by decide +kernel))
  have ad := (row 1468527656842 2641807540224 27 5814699878 10460353203 n (by decide) (by decide +kernel))
  have uc : 9*C n-1 = (8811165941081+15850845241344*n) := by unfold C; omega
  have ud : 9*D n-1 = (13216748911577+23776267862016*n) := by unfold D; omega
  have pc : P (9*C n-1) ↔ P (Y n) := by
    rw [uc]
    have v := label inv 22 (8811165941081+15850845241344*n)
    rw [(row 8811165941081 15850845241344 22 1531443589 2754990144 n (by decide) (by decide +kernel))] at v
    exact v
  have high : P (9*D n-1) ↔ P (9*C n-1) := by
    rw [ud,uc]
    exact move inv ((row 13216748911577 23776267862016 13 130683186260 235092492288 n (by decide) (by decide +kernel)).trans (row 8811165941081 15850845241344 14 130683186260 235092492288 n (by decide) (by decide +kernel)).symm)
  have low : P (D n) ↔ P (C n) := move inv (ad.trans ac.symm)
  exact ⟨move inv (ac.trans am.symm),pc,⟨fun q => low.symm.trans (q.trans high),
    fun q => low.trans (q.trans high.symm)⟩⟩
theorem least_cut (n b : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (diff : ¬(P (M n) ↔ P 1)) (minimum : ∀ y, 0 < y → y < M n → (P y ↔ P 1))
    (earlier : ∀ c, 0 < c → S c → c < b → Q P c) :
    S (C n) ∧ ¬Q P (C n) ∧ b ≤ 432*M n+442 ∧ b < D n := by
  have guard : drops (M n) (Nat.size (M n)) (M n) = false := by
    cases h : drops (M n) (Nat.size (M n)) (M n) with
    | false => rfl
    | true =>
      obtain ⟨y,py,lt,hit⟩ := drops_sound inv _ _ _ h
      exact (diff (hit.trans (minimum y py lt))).elim
  have sc := sibling_live n guard
  obtain ⟨lo,hi,_⟩ := contacts n inv
  have small := minimum (Y n) (by unfold Y; omega) (by unfold Y M; omega)
  have bad : ¬Q P (C n) := fun q => diff (lo.symm.trans (q.trans (hi.trans small)))
  have bound : b ≤ C n := le_of_not_gt (fun h => bad (earlier _ (by unfold C; omega) sc h))
  exact ⟨sc,bad,by unfold C at bound; unfold M; omega,by unfold C at bound; unfold D; omega⟩
private theorem transfer (k : ℕ) (table : paperRequests.all rateCheck=true) :
    S (D (1+2*k)) → S (C (1+2*k)) := by
  intro live
  rw [show D (1+2*k)=4110335197066+5283615080448*k by unfold D; omega] at live
  obtain ⟨r,mem,z,_,filed,_,guard⟩ := sparse_iff.mp live
  have ok := List.all_eq_true.mp table r mem
  simp only [rateCheck,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl | dead
  · have eq : z=4552+8192*(1+2*k) := by dsimp [parent,owner] at filed; omega
    subst z
    apply sibling_live
    rw [show M (1+2*k)=879855+497664*(4552+8192*(1+2*k)) by unfold M; omega]
    exact guard
  · exact False.elim (Bool.noConfusion ((OneFamilySparseDeadCylinder.sound dead filed).symm.trans guard))

theorem original_of_table (k : ℕ) (table : paperRequests.all rateCheck=true)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (D (1+2*k))) : Q P (D (1+2*k)) := by
  apply (contacts (1+2*k) inv).2.2.mpr
  apply OneFamilySparseSourcePrice.comparison (by unfold C; omega) (by unfold C; omega) (by unfold C D; omega) _ below
  exact transfer k table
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



theorem original (k : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (D (1+2*k))) : Q P (D (1+2*k)) :=
  original_of_table k catalogue inv below

#print axioms catalogue
#print axioms contacts
#print axioms least_cut
#print axioms original
end CollatzConjecture.OneFamilySaturated4582Return
