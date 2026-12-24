import Collatz.Community.Ledger.OneFamilySaturated4582Return

namespace CollatzConjecture.OneFamilyForced16337Section

open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilySparseDeadCylinder (rawCheck)
open private row move label from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

abbrev B (k : ℕ) := 1468527656842 + 5283615080448*k
abbrev primary (k : ℕ) := 2266246383 + 8153726976*k
abbrev A (k : ℕ) := 201671583 + 725594112*k
abbrev E (k : ℕ) := 163169739658 + 587068342272*k
abbrev F (k : ℕ) := 179263630 + 644972544*k
abbrev X (k : ℕ) := 35893210 + 129140163*k
abbrev Live (z : ℕ) := drops z (Nat.size z) z = false

def alternate : RequestRay := ⟨4596639,2985984,33471709066,21743271936⟩
def sibling : RequestRay := ⟨4596639,2985984,3719078794,2415919104⟩
def rateCheck (r : RequestRay) : Bool :=
  decide (r = OneFamilySaturated4582Return.owner) || decide (r = alternate) ||
    rawCheck 1468527656842 5283615080448 r

private def block := numericGroup15[15]'(by decide +kernel)
private theorem registered : sibling ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block, List.mem_flatten.mpr ⟨numericGroup15, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 15) (show verifiedPackedGroups[15]? = some numericGroup15 from rfl)
  · exact List.getElem_mem (n := 15) (by decide +kernel : 15 < numericGroup15.length)
  · exact List.mem_of_getElem? (i := 16) (by decide +kernel :
      (certifiedReader block.count block.start block.bits)[16]? = some sibling)

theorem registered_owner : alternate ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block, List.mem_flatten.mpr ⟨numericGroup15, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 15) (show verifiedPackedGroups[15]? = some numericGroup15 from rfl)
  · exact List.getElem_mem (n := 15) (by decide +kernel : 15 < numericGroup15.length)
  · exact List.mem_of_getElem? (i := 15) (by decide +kernel :
      (certifiedReader block.count block.start block.bits)[15]? = some alternate)

private theorem E_issued (k : ℕ) (live : Live (A k)) : S (E k) := by
  let t := 66+243*k
  have z : A k = source sibling t := by dsimp [A,source,sibling,t]; omega
  rw [show E k = parent sibling t by dsimp [E,parent,sibling,t]; omega]
  rw [z] at live
  exact sparse_of_request (fuel := Nat.size) (r := sibling) (t := t) registered
    (by decide) (by dsimp [parent,sibling,t]; omega) live

private theorem registeredB (k : ℕ) (live : Live (A k)) : S (B k) := by
  let t := 66+243*k
  have z : A k = source alternate t := by dsimp [A,source,alternate,t]; omega
  rw [show B k = parent alternate t by dsimp [B,parent,alternate,t]; omega]
  rw [z] at live
  exact sparse_of_request (fuel := Nat.size) (r := alternate) (t := t) registered_owner
    (by decide) (by dsimp [parent,alternate,t]; omega) live

private theorem owners (k : ℕ) (table : paperRequests.all rateCheck = true) (s : S (B k)) :
    Live (primary k) ∨ Live (A k) := by
  obtain ⟨r,mem,z,_,filed,_,guard⟩ := sparse_iff.mp s
  have check := List.all_eq_true.mp table r mem
  simp only [rateCheck,Bool.or_eq_true,decide_eq_true_eq] at check
  rcases check with (rfl | rfl) | dead
  · have eq : source OneFamilySaturated4582Return.owner z = primary k := by
      dsimp [parent,OneFamilySaturated4582Return.owner,B] at filed
      dsimp [source,OneFamilySaturated4582Return.owner,primary]; omega
    exact Or.inl (eq ▸ guard)
  · have eq : source alternate z = A k := by
      dsimp [parent,alternate,B] at filed; dsimp [source,alternate,A]; omega
    exact Or.inr (eq ▸ guard)
  · exact False.elim (Bool.noConfusion ((OneFamilySparseDeadCylinder.sound dead filed).symm.trans guard))

private def block4582 := numericGroup04[7]'(by decide +kernel)
private theorem primaryRegistered : OneFamilySaturated4582Return.sibling ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block4582, List.mem_flatten.mpr ⟨numericGroup04, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 4) (show verifiedPackedGroups[4]? = some numericGroup04 from rfl)
  · exact List.getElem_mem (n := 7) (by decide +kernel : 7 < numericGroup04.length)
  · exact List.mem_of_getElem? (i := 36) (by decide +kernel :
      (certifiedReader block4582.count block4582.start block4582.bits)[36]? = some OneFamilySaturated4582Return.sibling)
private theorem primaryIssued (n : ℕ) (guard : drops (OneFamilySaturated4582Return.M n) (Nat.size (OneFamilySaturated4582Return.M n)) (OneFamilySaturated4582Return.M n) = false) : S (OneFamilySaturated4582Return.C n) := by
  let t := 4552+8192*n
  have eq : OneFamilySaturated4582Return.M n = 879855+497664*t := by dsimp [OneFamilySaturated4582Return.M,t]; omega
  rw [show OneFamilySaturated4582Return.C n = parent OneFamilySaturated4582Return.sibling t by dsimp [OneFamilySaturated4582Return.C,parent,OneFamilySaturated4582Return.sibling,t]; omega]
  rw [eq] at guard
  exact sparse_of_request (fuel := Nat.size) (r := OneFamilySaturated4582Return.sibling) (t := t) primaryRegistered
    (by decide) (by dsimp [parent,OneFamilySaturated4582Return.sibling,t]; omega) guard

private theorem mainPrice (k : ℕ) (live : Live (primary k)) : S (OneFamilySaturated4582Return.C (2*k)) := by
  apply primaryIssued
  rw [show OneFamilySaturated4582Return.M (2*k) = primary k by unfold primary OneFamilySaturated4582Return.M; omega]
  exact live

theorem labels (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (live : Live (A k)) (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B k)) :
    (P (B k) ↔ P (X k)) ∧ (P (B k) ↔ P (F k)) ∧ (P (9*B k-1) ↔ P (A k)) := by
  have paid : Q P (E k) := OneFamilySparseSourcePrice.comparison
    (by unfold E; omega) (by unfold E; omega) (by unfold E B; omega) (fun _ => E_issued k live) below
  have low : P (B k) ↔ P (9*E k-1) := by
    rw [show 9*E k-1=1468527656921+5283615080448*k by unfold E; omega]
    exact move inv ((row 1468527656842 5283615080448 16 49006194851 176319369216 k (by decide) (by decide +kernel)).trans
      (row 1468527656921 5283615080448 16 49006194851 176319369216 k (by decide) (by decide +kernel)).symm)
  have high : P (9*B k-1) ↔ P (A k) := by
    rw [show 9*B k-1=13216748911577+47552535724032*k by unfold B; omega]
    exact move inv ((row 13216748911577 47552535724032 28 323038883 1162261467 k (by decide) (by decide +kernel)).trans
      (row 201671583 725594112 12 323038883 1162261467 k (by decide) (by decide +kernel)).symm)
  have eb : P (B k) ↔ P (E k) := low.trans paid.symm
  have atX := label inv 28 (E k)
  rw [row 163169739658 587068342272 28 35893210 129140163 k (by decide) (by decide +kernel)] at atX
  have atF := label inv 13 (E k)
  rw [row 163169739658 587068342272 13 179263630 644972544 k (by decide) (by decide +kernel)] at atF
  exact ⟨eb.trans atX, eb.trans atF, high⟩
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



private theorem from_primary {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (transfer : S (B k) → Live (primary k))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B k)) : Q P (B k) := by
  have c := OneFamilySaturated4582Return.contacts (2*k) inv
  have eq : OneFamilySaturated4582Return.D (2*k)=B k := by unfold OneFamilySaturated4582Return.D B; omega
  rw [eq] at c
  apply c.2.2.mpr
  apply OneFamilySparseSourcePrice.comparison (by unfold OneFamilySaturated4582Return.C; omega)
    (by unfold OneFamilySaturated4582Return.C; omega) (by unfold OneFamilySaturated4582Return.C B; omega) _ below
  exact fun sb => mainPrice k (transfer sb)

theorem original_of_drop (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B k))
    (dead : drops (A k) (Nat.size (A k)) (A k) = true) : Q P (B k) :=
  from_primary inv k (fun sb => (owners k catalogue sb).resolve_right (fun live => Bool.noConfusion (dead.symm.trans live))) below

theorem forced (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B k)) (bad : ¬Q P (B k)) :
    Live (A k) ∧ drops (primary k) (Nat.size (primary k)) (primary k) = true := by
  constructor
  · cases h : drops (A k) (Nat.size (A k)) (A k) with
    | false => exact h
    | true => exact False.elim (bad (original_of_drop k inv below h))
  · cases h : drops (primary k) (Nat.size (primary k)) (primary k) with
    | false => exact False.elim (bad (from_primary inv k (fun _ => h) below))
    | true => rfl

theorem original_issuer (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B k)) (bad : ¬Q P (B k)) :
    S (B k) ∧ S (E k) :=
  ⟨registeredB k (forced k inv below bad).1, E_issued k (forced k inv below bad).1⟩

theorem least_bounds (k m : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B k)) (bad : ¬Q P (B k))
    (smaller : ∀ n, 0 < n → n < m → (P n ↔ P 1)) :
    m ≤ A k ∧ (¬(P (B k) ↔ P 1) → m ≤ X k) := by
  obtain ⟨bx,bf,ua⟩ := labels k inv (forced k inv below bad).1 below
  constructor
  · by_contra no
    have am : A k < m := by omega
    have fm : F k < m := by unfold F A at *; omega
    exact bad ((bf.trans (smaller _ (by unfold F; omega) fm)).trans
      (ua.trans (smaller _ (by unfold A; omega) am)).symm)
  · intro opposite
    by_contra no
    exact opposite (bx.trans (smaller _ (by unfold X; omega) (by omega)))

/-- This test includes a source horizon and affirms a strict drop on each retained residue. -/
def deadMask (r : ℕ) : Bool := rawCheck (B r) (5283615080448*512) alternate

theorem mask_count : ((List.range 512).filter deadMask).length = 441 := by decide +kernel

theorem original_on_mask (r n : ℕ) (tested : deadMask r = true)
    {P : ℕ → Prop} (inv : ∀ t, P t ↔ P (shortcutStep t))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B (r+512*n))) :
    Q P (B (r+512*n)) := by
  apply original_of_drop (r+512*n) inv below
  let z := 66+243*(r+512*n)
  have price : parent alternate z = B r + (5283615080448*512)*n := by
    dsimp [parent,alternate,z,B]; omega
  have bad := OneFamilySparseDeadCylinder.sound (r := alternate) (D := 5283615080448*512)
    (B := B r) (t := z) (j := n) tested price
  rw [show source alternate z=A (r+512*n) by dsimp [source,alternate,z,A]; omega] at bad
  exact bad

#print axioms mask_count
#print axioms original_on_mask

/-- Original failure forces an even cofactor. For the opposite B arm this
recovers the sharp uniform lower-arm ceiling of the historical 512-way LP. -/
theorem lower_ceiling (k m : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B k)) (bad : ¬Q P (B k))
    (smaller : ∀ n, 0 < n → n < m → (P n ↔ P 1)) (opposite : ¬(P (B k) ↔ P 1)) :
    268435456*m + 10440686 ≤ 2187*B k := by
  have al := (forced k inv below bad).1
  let t := k/2
  have even : k = 2*t := by
    by_contra no
    have odd : k=1+2*t := by dsimp [t] at *; omega
    have eq : parent alternate (66+243*k) = B 1 + (2*5283615080448)*t := by
      dsimp [parent,alternate,B]; omega
    have h := OneFamilySparseDeadCylinder.sound (r := alternate) (D := 2*5283615080448)
       (B := B 1) (t := 66+243*k) (j := t) (by decide +kernel) eq
    rw [show source alternate (66+243*k)=A k by dsimp [source,alternate,A]; omega] at h
    exact Bool.noConfusion (h.symm.trans al)
  have cmp : P (X k) ↔ P (11964403+43046721*k) := by
    rw [show X k=35893210+258280326*t by dsimp [X]; omega,
        show 11964403+43046721*k=11964403+86093442*t by omega]
    exact move inv ((row 35893210 258280326 1 17946605 129140163 t (by decide) (by decide +kernel)).trans
      (row 11964403 86093442 1 17946605 129140163 t (by decide) (by decide +kernel)).symm)
  have bp := ((labels k inv al below).1).trans cmp
  have small : m ≤ 11964403+43046721*k := by
    by_contra no
    exact opposite (bp.trans (smaller _ (by omega) (by omega)))
  unfold B
  omega
#print axioms lower_ceiling

#print axioms catalogue
#print axioms registered_owner
#print axioms original_issuer
#print axioms labels
#print axioms original_of_drop
#print axioms forced
#print axioms least_bounds
end CollatzConjecture.OneFamilyForced16337Section
