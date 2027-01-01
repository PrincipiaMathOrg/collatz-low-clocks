import Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

namespace CollatzConjecture.OneFamilyBinarySource48294683
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport
open private row move label from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
def high9240 : RequestRay := ⟨748315,497664,10898146954,7247757312⟩
def offer9241 : RequestRay := ⟨748315,497664,3632715658,2415919104⟩
def high16960 : RequestRay := ⟨3029787,2985984,78443512714,77309411328⟩
def offer16959 : RequestRay := ⟨3029787,2985984,96953194,95551488⟩
def high16988 : RequestRay := ⟨4123419,2985984,67558112650,48922361856⟩
def offer16987 : RequestRay := ⟨4123419,2985984,1187544970,859963392⟩
def high16990 : RequestRay := ⟨4786971,2985984,78429748618,48922361856⟩
def offer16989 : RequestRay := ⟨4786971,2985984,1378647946,859963392⟩
def high17024 : RequestRay := ⟨3164955,2985984,51854638474,48922361856⟩
def offer17023 : RequestRay := ⟨3164955,2985984,911507338,859963392⟩
def high18612 : RequestRay := ⟨149826331,107495424,6546012296698,4696546738176⟩
def offer18611 : RequestRay := ⟨149826331,107495424,1198610650,859963392⟩
def high18717 : RequestRay := ⟨113994523,107495424,22412235390346,21134460321792⟩
def offer18716 : RequestRay := ⟨113994523,107495424,32830422922,30958682112⟩

def rateCheck (r : RequestRay) : Bool := decide (
    r.sourceBase % r.sourceStride.gcd 67108864 ≠ 48294683 % r.sourceStride.gcd 67108864 ∨
    (9*r.parentBase ≤ 131072*r.sourceBase+81850 ∧ 9*r.parentStride ≤ 131072*r.sourceStride) ∨
    r = high9240 ∨ r = high16960 ∨ r = high16988 ∨ r = high16990 ∨ r = high17024 ∨ r = high18612 ∨ r = high18717)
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




private def block9241 := numericGroup09[0]'(by decide +kernel)
private theorem issued9241 : offer9241 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block9241, List.mem_flatten.mpr ⟨numericGroup09, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 9) (show verifiedPackedGroups[9]? = some numericGroup09 from rfl)
  · exact List.getElem_mem (n := 0) (by decide +kernel : 0 < numericGroup09.length)
  · exact List.mem_of_getElem? (i := 23) (by decide +kernel :
      (certifiedReader block9241.count block9241.start block9241.bits)[23]? = some offer9241)

private def block16959 := numericGroup16[8]'(by decide +kernel)
private theorem issued16959 : offer16959 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block16959, List.mem_flatten.mpr ⟨numericGroup16, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 16) (show verifiedPackedGroups[16]? = some numericGroup16 from rfl)
  · exact List.getElem_mem (n := 8) (by decide +kernel : 8 < numericGroup16.length)
  · exact List.mem_of_getElem? (i := 61) (by decide +kernel :
      (certifiedReader block16959.count block16959.start block16959.bits)[61]? = some offer16959)

private def block16987 := numericGroup16[9]'(by decide +kernel)
private theorem issued16987 : offer16987 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block16987, List.mem_flatten.mpr ⟨numericGroup16, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 16) (show verifiedPackedGroups[16]? = some numericGroup16 from rfl)
  · exact List.getElem_mem (n := 9) (by decide +kernel : 9 < numericGroup16.length)
  · exact List.mem_of_getElem? (i := 25) (by decide +kernel :
      (certifiedReader block16987.count block16987.start block16987.bits)[25]? = some offer16987)

private def block16989 := numericGroup16[9]'(by decide +kernel)
private theorem issued16989 : offer16989 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block16989, List.mem_flatten.mpr ⟨numericGroup16, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 16) (show verifiedPackedGroups[16]? = some numericGroup16 from rfl)
  · exact List.getElem_mem (n := 9) (by decide +kernel : 9 < numericGroup16.length)
  · exact List.mem_of_getElem? (i := 27) (by decide +kernel :
      (certifiedReader block16989.count block16989.start block16989.bits)[27]? = some offer16989)

private def block17023 := numericGroup16[9]'(by decide +kernel)
private theorem issued17023 : offer17023 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block17023, List.mem_flatten.mpr ⟨numericGroup16, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 16) (show verifiedPackedGroups[16]? = some numericGroup16 from rfl)
  · exact List.getElem_mem (n := 9) (by decide +kernel : 9 < numericGroup16.length)
  · exact List.mem_of_getElem? (i := 61) (by decide +kernel :
      (certifiedReader block17023.count block17023.start block17023.bits)[61]? = some offer17023)

private def block18611 := numericGroup18[2]'(by decide +kernel)
private theorem issued18611 : offer18611 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block18611, List.mem_flatten.mpr ⟨numericGroup18, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 18) (show verifiedPackedGroups[18]? = some numericGroup18 from rfl)
  · exact List.getElem_mem (n := 2) (by decide +kernel : 2 < numericGroup18.length)
  · exact List.mem_of_getElem? (i := 49) (by decide +kernel :
      (certifiedReader block18611.count block18611.start block18611.bits)[49]? = some offer18611)

private def block18716 := numericGroup18[4]'(by decide +kernel)
private theorem issued18716 : offer18716 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block18716, List.mem_flatten.mpr ⟨numericGroup18, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 18) (show verifiedPackedGroups[18]? = some numericGroup18 from rfl)
  · exact List.getElem_mem (n := 4) (by decide +kernel : 4 < numericGroup18.length)
  · exact List.mem_of_getElem? (i := 26) (by decide +kernel :
      (certifiedReader block18716.count block18716.start block18716.bits)[26]? = some offer18716)
private theorem same_header (r : RequestRay) (t M : ℕ) (src : source r t = M)
    (sectionM : M % 67108864 = 48294683) :
    r.sourceBase % r.sourceStride.gcd 67108864 = 48294683 % r.sourceStride.gcd 67108864 := by
  let g := r.sourceStride.gcd 67108864
  have sa : g ∣ r.sourceStride*t := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left _ _) _
  have eq : M%g = r.sourceBase%g := by
    rw [←src]; change (r.sourceBase+r.sourceStride*t)%g=_
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd sa]
    simp
  have here := Nat.mod_mod_of_dvd M (Nat.gcd_dvd_right r.sourceStride 67108864)
  rw [sectionM] at here
  exact eq.symm.trans here.symm

private theorem sibling_cap {P : ℕ → Prop} {M b c y : ℕ}
    (bad : ¬P M) (prior : ∀ n, 0 < n → n < M → P n)
    (earlier : ∀ x, 0 < x → S x → x < b → Q P x)
    (s : S c) (cp : 0 < c) (room : 9*c ≤ 131072*M+81850)
    (yp : 0 < y) (small : y < M)
    (paths : ((P c ↔ P M) ∧ (P (9*c-1) ↔ P y)) ∨
             ((P (9*c-1) ↔ P M) ∧ (P c ↔ P y))) : 9*b ≤ 131072*M+81850 := by
  by_contra no
  have paid := earlier c cp s (by omega)
  have py := prior y yp small
  rcases paths with ⟨lo,hi⟩ | ⟨hi,lo⟩
  · exact bad (lo.mp (paid.mpr (hi.mpr py)))
  · exact bad (hi.mp (paid.mp (lo.mpr py)))

private theorem resolve9240 {P : ℕ → Prop} (M b t : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (bad : ¬P M) (prior : ∀ n, 0 < n → n < M → P n)
    (earlier : ∀ x, 0 < x → S x → x < b → Q P x)
    (guard : drops M (Nat.size M) M = false)
    (src : source high9240 t = M) (sectionM : M % 67108864 = 48294683) :
    9*b ≤ 131072*M+81850 := by
  change 748315+497664*t=M at src
  have splitM := Nat.mod_add_div M 67108864
  rw [sectionM] at splitM
  have bez : t+32768*(46*t+6203*194) = 26256+32768*(6203*(M/67108864)+46*26256) := by omega
  have tm := congrArg (fun q : ℕ => q % 32768) bez
  simp only [Nat.add_mul_mod_self_left] at tm
  let j := t/32768
  have tt : t = 26256+32768*j := by dsimp [j]; omega
  have mm : M=13067414299+16307453952*j := by omega
  let c := 63436004710282+79164837199872*j
  have eq : parent offer9241 t = c := by dsimp [parent,offer9241,c]; omega
  have se : source offer9241 t=M := src
  have issued : S c := by
    rw [←eq]
    apply sparse_of_request (fuel := Nat.size) (r := offer9241) (t := t) issued9241 (by decide)
    · dsimp [parent,offer9241]; omega
    · rw [se]; exact guard
  apply sibling_cap (c := c) (y := 7350420544+9172942848*j) bad prior earlier issued
    (by dsimp [c]; omega) (by dsimp [c]; omega) (by omega) (by omega)
  apply Or.inr
  have high : 9*c-1=570924042392537+712483534798848*j := by dsimp [c]; omega
  rw [high,mm]
  constructor
  · exact move inv ((row 570924042392537 712483534798848 43 25146126938 31381059609 j (by decide) (by decide +kernel)).trans (row 13067414299 16307453952 26 25146126938 31381059609 j (by decide) (by decide +kernel)).symm)
  · have lab := label inv 21 (63436004710282+79164837199872*j)
    rw [(row 63436004710282 79164837199872 21 7350420544 9172942848 j (by decide) (by decide +kernel))] at lab
    exact lab

private theorem resolve16960 {P : ℕ → Prop} (M b t : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (bad : ¬P M) (prior : ∀ n, 0 < n → n < M → P n)
    (earlier : ∀ x, 0 < x → S x → x < b → Q P x)
    (guard : drops M (Nat.size M) M = false)
    (src : source high16960 t = M) (sectionM : M % 67108864 = 48294683) :
    9*b ≤ 131072*M+81850 := by
  change 3029787+2985984*t=M at src
  have splitM := Nat.mod_add_div M 67108864
  rw [sectionM] at splitM
  have bez : t+16384*(335*t+7529*223) = 5027+16384*(7529*(M/67108864)+335*5027) := by omega
  have tm := congrArg (fun q : ℕ => q % 16384) bez
  simp only [Nat.add_mul_mod_self_left] at tm
  let j := t/16384
  have tt : t = 5027+16384*j := by dsimp [j]; omega
  have mm : M=15013571355+48922361856*j := by omega
  let c := 480434283370+1565515579392*j
  have eq : parent offer16959 t = c := by dsimp [parent,offer16959,c]; omega
  have se : source offer16959 t=M := src
  have issued : S c := by
    rw [←eq]
    apply sparse_of_request (fuel := Nat.size) (r := offer16959) (t := t) issued16959 (by decide)
    · dsimp [parent,offer16959]; omega
    · rw [se]; exact guard
  apply sibling_cap (c := c) (y := 12840529628+41841412812*j) bad prior earlier issued
    (by dsimp [c]; omega) (by dsimp [c]; omega) (by omega) (by omega)
  apply Or.inl
  have high : 9*c-1=4323908550329+14089640214528*j := by dsimp [c]; omega
  rw [high,mm]
  constructor
  · exact move inv ((row 480434283370 1565515579392 6 22520357033 73383542784 j (by decide) (by decide +kernel)).trans (row 15013571355 48922361856 1 22520357033 73383542784 j (by decide) (by decide +kernel)).symm)
  · have lab := label inv 29 (4323908550329+14089640214528*j)
    rw [(row 4323908550329 14089640214528 29 12840529628 41841412812 j (by decide) (by decide +kernel))] at lab
    exact lab

private theorem resolve16988 {P : ℕ → Prop} (M b t : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (bad : ¬P M) (prior : ∀ n, 0 < n → n < M → P n)
    (earlier : ∀ x, 0 < x → S x → x < b → Q P x)
    (guard : drops M (Nat.size M) M = false)
    (src : source high16988 t = M) (sectionM : M % 67108864 = 48294683) :
    9*b ≤ 131072*M+81850 := by
  change 4123419+2985984*t=M at src
  have splitM := Nat.mod_add_div M 67108864
  rw [sectionM] at splitM
  have bez : t+16384*(335*t+7529*445) = 10016+16384*(7529*(M/67108864)+335*10016) := by omega
  have tm := congrArg (fun q : ℕ => q % 16384) bez
  simp only [Nat.add_mul_mod_self_left] at tm
  let j := t/16384
  have tt : t = 10016+16384*j := by dsimp [j]; omega
  have mm : M=29911739163+48922361856*j := by omega
  let c := 8614580879242+14089640214528*j
  have eq : parent offer16987 t = c := by dsimp [parent,offer16987,c]; omega
  have se : source offer16987 t=M := src
  have issued : S c := by
    rw [←eq]
    apply sparse_of_request (fuel := Nat.size) (r := offer16987) (t := t) issued16987 (by decide)
    · dsimp [parent,offer16987]; omega
    · rw [se]; exact guard
  apply sibling_cap (c := c) (y := 20213221961+33059881728*j) bad prior earlier issued
    (by dsimp [c]; omega) (by dsimp [c]; omega) (by omega) (by omega)
  apply Or.inl
  have high : 9*c-1=77531227913177+126806761930752*j := by dsimp [c]; omega
  rw [high,mm]
  constructor
  · exact move inv ((row 8614580879242 14089640214528 10 75714089759 123834728448 j (by decide) (by decide +kernel)).trans (row 29911739163 48922361856 5 75714089759 123834728448 j (by decide) (by decide +kernel)).symm)
  · have lab := label inv 23 (77531227913177+126806761930752*j)
    rw [(row 77531227913177 126806761930752 23 20213221961 33059881728 j (by decide) (by decide +kernel))] at lab
    exact lab

private theorem resolve16990 {P : ℕ → Prop} (M b t : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (bad : ¬P M) (prior : ∀ n, 0 < n → n < M → P n)
    (earlier : ∀ x, 0 < x → S x → x < b → Q P x)
    (guard : drops M (Nat.size M) M = false)
    (src : source high16990 t = M) (sectionM : M % 67108864 = 48294683) :
    9*b ≤ 131072*M+81850 := by
  change 4786971+2985984*t=M at src
  have splitM := Nat.mod_add_div M 67108864
  rw [sectionM] at splitM
  have bez : t+16384*(335*t+7529*121) = 2734+16384*(7529*(M/67108864)+335*2734) := by omega
  have tm := congrArg (fun q : ℕ => q % 16384) bez
  simp only [Nat.add_mul_mod_self_left] at tm
  let j := t/16384
  have tt : t = 2734+16384*j := by dsimp [j]; omega
  have mm : M=8168467227+48922361856*j := by omega
  let c := 2352518561674+14089640214528*j
  have eq : parent offer16989 t = c := by dsimp [parent,offer16989,c]; omega
  have se : source offer16989 t=M := src
  have issued : S c := by
    rw [←eq]
    apply sparse_of_request (fuel := Nat.size) (r := offer16989) (t := t) issued16989 (by decide)
    · dsimp [parent,offer16989]; omega
    · rw [se]; exact guard
  apply sibling_cap (c := c) (y := 5519941193+33059881728*j) bad prior earlier issued
    (by dsimp [c]; omega) (by dsimp [c]; omega) (by omega) (by omega)
  apply Or.inl
  have high : 9*c-1=21172667055065+126806761930752*j := by dsimp [c]; omega
  rw [high,mm]
  constructor
  · exact move inv ((row 2352518561674 14089640214528 10 20676432671 123834728448 j (by decide) (by decide +kernel)).trans (row 8168467227 48922361856 5 20676432671 123834728448 j (by decide) (by decide +kernel)).symm)
  · have lab := label inv 23 (21172667055065+126806761930752*j)
    rw [(row 21172667055065 126806761930752 23 5519941193 33059881728 j (by decide) (by decide +kernel))] at lab
    exact lab

private theorem resolve17024 {P : ℕ → Prop} (M b t : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (bad : ¬P M) (prior : ∀ n, 0 < n → n < M → P n)
    (earlier : ∀ x, 0 < x → S x → x < b → Q P x)
    (guard : drops M (Nat.size M) M = false)
    (src : source high17024 t = M) (sectionM : M % 67108864 = 48294683) :
    9*b ≤ 131072*M+81850 := by
  change 3164955+2985984*t=M at src
  have splitM := Nat.mod_add_div M 67108864
  rw [sectionM] at splitM
  have bez : t+16384*(335*t+7529*103) = 2330+16384*(7529*(M/67108864)+335*2330) := by omega
  have tm := congrArg (fun q : ℕ => q % 16384) bez
  simp only [Nat.add_mul_mod_self_left] at tm
  let j := t/16384
  have tt : t = 2330+16384*j := by dsimp [j]; omega
  have mm : M=6960507675+48922361856*j := by omega
  let c := 2004626210698+14089640214528*j
  have eq : parent offer17023 t = c := by dsimp [parent,offer17023,c]; omega
  have se : source offer17023 t=M := src
  have issued : S c := by
    rw [←eq]
    apply sparse_of_request (fuel := Nat.size) (r := offer17023) (t := t) issued17023 (by decide)
    · dsimp [parent,offer17023]; omega
    · rw [se]; exact guard
  apply sibling_cap (c := c) (y := 4703647817+33059881728*j) bad prior earlier issued
    (by dsimp [c]; omega) (by dsimp [c]; omega) (by omega) (by omega)
  apply Or.inl
  have high : 9*c-1=18041635896281+126806761930752*j := by dsimp [c]; omega
  rw [high,mm]
  constructor
  · exact move inv ((row 2004626210698 14089640214528 10 17618785055 123834728448 j (by decide) (by decide +kernel)).trans (row 6960507675 48922361856 5 17618785055 123834728448 j (by decide) (by decide +kernel)).symm)
  · have lab := label inv 23 (18041635896281+126806761930752*j)
    rw [(row 18041635896281 126806761930752 23 4703647817 33059881728 j (by decide) (by decide +kernel))] at lab
    exact lab

private theorem resolve18612 {P : ℕ → Prop} (M b t : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (bad : ¬P M) (prior : ∀ n, 0 < n → n < M → P n)
    (earlier : ∀ x, 0 < x → S x → x < b → Q P x)
    (guard : drops M (Nat.size M) M = false)
    (src : source high18612 t = M) (sectionM : M % 67108864 = 48294683) :
    9*b ≤ 131072*M+81850 := by
  change 149826331+107495424*t=M at src
  have splitM := Nat.mod_add_div M 67108864
  rw [sectionM] at splitM
  have bez : t+4096*(4256*t+2657*788) = 491+4096*(2657*(M/67108864)+4256*491) := by omega
  have tm := congrArg (fun q : ℕ => q % 4096) bez
  simp only [Nat.add_mul_mod_self_left] at tm
  let j := t/4096
  have tt : t = 491+4096*j := by dsimp [j]; omega
  have mm : M=52930079515+440301256704*j := by omega
  let c := 423440636122+3522410053632*j
  have eq : parent offer18611 t = c := by dsimp [parent,offer18611,c]; omega
  have se : source offer18611 t=M := src
  have issued : S c := by
    rw [←eq]
    apply sparse_of_request (fuel := Nat.size) (r := offer18611) (t := t) issued18611 (by decide)
    · dsimp [parent,offer18611]; omega
    · rw [se]; exact guard
  apply sibling_cap (c := c) (y := 30179372965+251048476872*j) bad prior earlier issued
    (by dsimp [c]; omega) (by dsimp [c]; omega) (by omega) (by omega)
  apply Or.inl
  have high : 9*c-1=3810965725097+31701690482688*j := by dsimp [c]; omega
  rw [high,mm]
  constructor
  · exact move inv ((row 423440636122 3522410053632 4 79395119273 660451885056 j (by decide) (by decide +kernel)).trans (row 52930079515 440301256704 1 79395119273 660451885056 j (by decide) (by decide +kernel)).symm)
  · have lab := label inv 26 (3810965725097+31701690482688*j)
    rw [(row 3810965725097 31701690482688 26 30179372965 251048476872 j (by decide) (by decide +kernel))] at lab
    exact lab

private theorem resolve18717 {P : ℕ → Prop} (M b t : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (bad : ¬P M) (prior : ∀ n, 0 < n → n < M → P n)
    (earlier : ∀ x, 0 < x → S x → x < b → Q P x)
    (guard : drops M (Nat.size M) M = false)
    (src : source high18717 t = M) (sectionM : M % 67108864 = 48294683) :
    9*b ≤ 131072*M+81850 := by
  change 113994523+107495424*t=M at src
  have splitM := Nat.mod_add_div M 67108864
  rw [sectionM] at splitM
  have bez : t+4096*(4256*t+2657*5162) = 3222+4096*(2657*(M/67108864)+4256*3222) := by omega
  have tm := congrArg (fun q : ℕ => q % 4096) bez
  simp only [Nat.add_mul_mod_self_left] at tm
  let j := t/4096
  have tt : t = 3222+4096*j := by dsimp [j]; omega
  have mm : M=346464250651+440301256704*j := by omega
  let c := 99781704187786+126806761930752*j
  have eq : parent offer18716 t = c := by dsimp [parent,offer18716,c]; omega
  have se : source offer18716 t=M := src
  have issued : S c := by
    rw [←eq]
    apply sparse_of_request (fuel := Nat.size) (r := offer18716) (t := t) issued18716 (by decide)
    · dsimp [parent,offer18716]; omega
    · rw [se]; exact guard
  apply sibling_cap (c := c) (y := 234127436105+297538935552*j) bad prior earlier issued
    (by dsimp [c]; omega) (by dsimp [c]; omega) (by omega) (by omega)
  apply Or.inl
  have high : 9*c-1=898035337690073+1141260857376768*j := by dsimp [c]; omega
  rw [high,mm]
  constructor
  · exact move inv ((row 99781704187786 126806761930752 10 876987634463 1114512556032 j (by decide) (by decide +kernel)).trans (row 346464250651 440301256704 5 876987634463 1114512556032 j (by decide) (by decide +kernel)).symm)
  · have lab := label inv 23 (898035337690073+1141260857376768*j)
    rw [(row 898035337690073 1141260857376768 23 234127436105 297538935552 j (by decide) (by decide +kernel))] at lab
    exact lab
private theorem of_one {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (one : P 1)
    (M b : ℕ) (positive : 0 < M) (bad : ¬P M)
    (prior : ∀ n, 0 < n → n < M → P n)
    (earlier : ∀ x, 0 < x → S x → x < b → Q P x)
    (sectionM : M % 67108864 = 48294683) : 9*b ≤ 131072*M+81850 := by
  classical
  -- The separating-request step of OneFamilySparseExactIssuer.request_at_least_failure.
  have large : 1 < M := by
    by_contra! no
    have eq : M=1 := by omega
    exact bad (eq ▸ one)
  have never (h : ℕ) : drops M h M=false := by
    cases value : drops M h M with
    | false => rfl
    | true =>
      obtain ⟨y,pos,small,labels⟩ := drops_sound inv M h M value
      exact False.elim (bad (labels.mpr (prior y pos small)))
  have sep : ∃ r ∈ paperRequests, ∃ t, source r t=M ∧ ¬Q P (parent r t) := by
    by_contra no
    obtain ⟨y,pos,small,labels⟩ := OneFamilyPaperSourceRule.sourceRule_paperRequests P inv M large (by
      intro r mem t eq
      by_contra fail
      exact no ⟨r,mem,t,eq,fail⟩)
    exact bad (labels.mpr (prior y pos small))
  obtain ⟨r,mem,t,src,fail⟩ := sep
  obtain ⟨stride,bounds⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
  obtain ⟨pos,profile,_⟩ := bounds t
  have sp : S (parent r t) :=
    sparse_of_request mem stride profile (src.symm ▸ never (Nat.size M))
  have check := List.all_eq_true.mp catalogue r mem
  simp only [rateCheck,decide_eq_true_eq] at check
  rcases check with wrong | direct | eq | eq | eq | eq | eq | eq | eq
  · exact False.elim (wrong (same_header r t M src sectionM))
  · obtain ⟨u,v⟩ := direct
    have vs := Nat.mul_le_mul_right t v
    have bound : 9*parent r t ≤ 131072*M+81850 := by
      rw [←src]; simp only [parent,source,Nat.mul_add,←Nat.mul_assoc]
      omega
    by_contra no
    exact fail (earlier _ pos sp (by omega))
  · subst r; exact resolve9240 M b t inv bad prior earlier (never _) src sectionM
  · subst r; exact resolve16960 M b t inv bad prior earlier (never _) src sectionM
  · subst r; exact resolve16988 M b t inv bad prior earlier (never _) src sectionM
  · subst r; exact resolve16990 M b t inv bad prior earlier (never _) src sectionM
  · subst r; exact resolve17024 M b t inv bad prior earlier (never _) src sectionM
  · subst r; exact resolve18612 M b t inv bad prior earlier (never _) src sectionM
  · subst r; exact resolve18717 M b t inv bad prior earlier (never _) src sectionM

/-- On the entire 26-bit section, with unrestricted ternary parameter, the same
invariant label and its earlier genuinely issued Sparse prices imply the plane. -/
theorem plane {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (M b : ℕ) (positive : 0 < M) (opposite : ¬(P M ↔ P 1))
    (prior : ∀ n, 0 < n → n < M → (P n ↔ P 1))
    (earlier : ∀ x, 0 < x → S x → x < b → Q P x)
    (sectionM : M % 67108864 = 48294683) : 9*b ≤ 131072*M+81850 := by
  let L : ℕ → Prop := fun n => P n ↔ P 1
  have change_label {x y : ℕ} (xy : P x ↔ P y) : L x ↔ L y :=
    ⟨fun h => xy.symm.trans h, fun h => xy.trans h⟩
  apply of_one (P := L) (fun n => change_label (inv n)) Iff.rfl M b positive opposite prior _ sectionM
  exact fun x pos filed smaller => change_label (earlier x pos filed smaller)

#print axioms catalogue
#print axioms plane
end CollatzConjecture.OneFamilyBinarySource48294683
