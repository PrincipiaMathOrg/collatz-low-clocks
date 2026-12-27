import Collatz.Community.Ledger.K24One

/-! A sharp 32/33 split at one K24 address with the 53,357 originals
and the single external form Y. No assumptions about the path length. -/
namespace CollatzConjecture.K24Sharp
open Function K24Tickets K24Arm K24Roundtrip K24Lanes
open NativeUpperPathAPI (Form value upper side Match)
open K24Barrier (input out sizeOk asForm padding)
open K24One (Y)
noncomputable section
set_option maxRecDepth 80000
set_option maxHeartbeats 80000000
set_option Elab.async false

def r : ℕ := 1768876032
def cut : List ℕ := [3650188171600263665017, 3650188171600263665027, 10950564514800790995038, 10950564514800790995076, 10950564514800790995077, 32851693544402372985067, 98555080633207118955197, 98555080633207118955364, 295665241899621356865917, 295665241899621356865949, 295665241899621356865967, 295665241899621356865971, 295665241899621356867024, 886995725698864070597870, 886995725698864070601049, 886995725698864070601077, 2660987177096592211786900, 2660987177096592211793657, 2660987177096592211794143, 2660987177096592211801931, 2660987177096592211803230, 2660987177096592211803377, 7982961531289776635371199, 7982961531289776635380571, 7982961531289776635412329, 23948884593869329906143164, 23948884593869329906188545, 23948884593869329906228934, 23948884593869329906230392, 23948884593869329906236989, 71846653781607989718235616, 71846653781607989718427043, 71846653781607989718427403, 71846653781607989718429701, 71846653781607989718577834, 71846653781607989718684910, 71846653781607989718686795, 215539961344823969155021666, 215539961344823969155322201, 215539961344823969156015738, 215539961344823969156073476, 215539961344823969156074211, 646619884034471907465829679, 646619884034471907465861805, 646619884034471907466090171, 646619884034471907466630054, 646619884034471907466713515, 646619884034471907466765202, 646619884034471907467908277, 646619884034471907468164198, 1939859652103415722397595811, 1939859652103415722405045462, 1939859652103415722405195811, 5819578956310247167185531197, 5819578956310247167193699129, 5819578956310247167193699201, 5819578956310247167200128909, 5819578956310247167212887183, 5819578956310247167213984853, 17458736868930741501640981216, 17458736868930741501641265026, 17458736868930741501641813855, 52376210606792224504843240850, 52376210606792224504900570274, 471385895461130020542601720112, 1414157686383390061627767298009, 1414157686383390061628646752948, 1414157686383390061632981920059, 4242473059150170184883415480886, 12727419177450510554694987778274, 38182257532351531664000045703832, 38182257532351531664090944083431]

def label (f : Form) := shortcutStep^[f.e+32] (value f r)
def block (e : Entry) := (group e).map asForm
def test (e : Entry) :=
  let xs := block e
  xs.all sizeOk && Nat.beq (flags 92 cut (input r) xs) (flags 92 cut (out r) xs)
def sub (i n : ℕ) := ((table.drop i).take n).all test

theorem separates : label buyer ∉ cut ∧ label (upper buyer) ∈ cut := by decide +kernel
theorem extra_inside : label Y ∈ cut ∧ label (upper Y) ∈ cut := by decide +kernel
theorem height : ∀ c∈cut, c<H := by decide +kernel
theorem count : cut.length=72 ∧ cut.Nodup := by decide +kernel
theorem address : r<2^32 ∧ r%4096=2048 ∧ r+2^32=6063843328 := by decide +kernel

theorem small {f : Form} (h : sizeOk f=true) :
    (input r f+1)*2^92≤2^239 ∧ (out r f+1)*2^92≤2^239 := by
  have b := K24Barrier.small h (show r≤K24Barrier.r0 by decide)
  exact ⟨le_trans (Nat.mul_le_mul_left _ (by decide : 2^92≤2^94)) b.1,
    le_trans (Nat.mul_le_mul_left _ (by decide : 2^92≤2^94)) b.2⟩

theorem pad {e : ℕ} (he : e≤60) (a : ℕ) :
    shortcutStep^[92] (2^(60-e)*a)=shortcutStep^[e+32] a := by
  rw [show 92=e+32+(60-e) by omega,iterate_add_apply,padding]

theorem keeps {e : Entry} (ok : test e=true) {f : Form} (hf : f∈block e) :
    label f∈cut ↔ label (upper f)∈cut := by
  obtain ⟨size,eq⟩:=Bool.and_eq_true_iff.mp ok
  have same : flags 92 cut (input r) (block e)=flags 92 cut (out r) (block e) :=
    by simpa using eq
  have h := K24Lanes.sound height (fun _ h => small (List.all_eq_true.mp size _ h)) same f hf
  have fs := List.all_eq_true.mp size _ hf
  unfold sizeOk at fs
  obtain ⟨he,_,_,ha,_⟩:=of_decide_eq_true fs
  unfold input out at h
  rw [pad he,pad he] at h
  unfold label
  rw [NativeUpperPathAPI.upper_value ha]
  exact h

theorem batch0 : sub 0 4 = true := by decide +kernel
theorem batch4 : sub 4 9 = true := by decide +kernel
theorem batch13 : sub 13 6 = true := by decide +kernel
theorem batch19 : sub 19 4 = true := by decide +kernel
theorem batch23 : sub 23 7 = true := by decide +kernel
theorem batch30 : sub 30 8 = true := by decide +kernel
theorem batch38 : sub 38 9 = true := by decide +kernel
theorem batch47 : sub 47 4 = true := by decide +kernel
theorem batch51 : sub 51 5 = true := by decide +kernel
theorem batch56 : sub 56 7 = true := by decide +kernel
theorem batch63 : sub 63 4 = true := by decide +kernel
theorem batch67 : sub 67 8 = true := by decide +kernel
theorem batch75 : sub 75 11 = true := by decide +kernel
theorem batch86 : sub 86 10 = true := by decide +kernel
theorem batch96 : sub 96 13 = true := by decide +kernel
theorem batch109 : sub 109 12 = true := by decide +kernel
theorem batch121 : sub 121 11 = true := by decide +kernel
theorem batch132 : sub 132 14 = true := by decide +kernel
theorem batch146 : sub 146 7 = true := by decide +kernel
theorem batch153 : sub 153 6 = true := by decide +kernel
theorem batch159 : sub 159 13 = true := by decide +kernel
theorem batch172 : sub 172 10 = true := by decide +kernel
theorem batch182 : sub 182 19 = true := by decide +kernel
theorem batch201 : sub 201 9 = true := by decide +kernel
theorem batch210 : sub 210 6 = true := by decide +kernel
theorem batch216 : sub 216 14 = true := by decide +kernel
theorem batch230 : sub 230 10 = true := by decide +kernel
theorem batch240 : sub 240 14 = true := by decide +kernel
theorem batch254 : sub 254 21 = true := by decide +kernel
theorem batch275 : sub 275 14 = true := by decide +kernel
theorem batch289 : sub 289 10 = true := by decide +kernel
theorem batch299 : sub 299 16 = true := by decide +kernel
theorem batch315 : sub 315 11 = true := by decide +kernel
theorem batch326 : sub 326 15 = true := by decide +kernel
theorem batch341 : sub 341 9 = true := by decide +kernel
theorem batch350 : sub 350 20 = true := by decide +kernel
theorem batch370 : sub 370 20 = true := by decide +kernel
theorem batch390 : sub 390 12 = true := by decide +kernel
theorem batch402 : sub 402 22 = true := by decide +kernel
theorem batch424 : sub 424 13 = true := by decide +kernel
theorem batch437 : sub 437 9 = true := by decide +kernel
theorem batch446 : sub 446 4 = true := by decide +kernel
theorem batch450 : sub 450 9 = true := by decide +kernel
theorem batch459 : sub 459 13 = true := by decide +kernel
theorem batch472 : sub 472 9 = true := by decide +kernel
theorem batch481 : sub 481 7 = true := by decide +kernel
theorem batch488 : sub 488 11 = true := by decide +kernel
theorem batch499 : sub 499 5 = true := by decide +kernel
theorem batch504 : sub 504 9 = true := by decide +kernel
theorem batch513 : sub 513 5 = true := by decide +kernel
theorem batch518 : sub 518 7 = true := by decide +kernel
theorem batch525 : sub 525 7 = true := by decide +kernel
theorem batch532 : sub 532 13 = true := by decide +kernel

theorem last_range : (table.drop 545).all test = true := by
  rw [List.drop_eq_nil_of_le (le_of_eq table_length)]
  rfl

theorem append_range (i n : ℕ) (h : sub i n = true)
    (tail : (table.drop (i+n)).all test=true) : (table.drop i).all test=true := by
  have ht : ((table.drop i).drop n).all test=true := by rw [List.drop_drop];exact tail
  have u := Bool.and_eq_true_iff.mpr ⟨h,ht⟩
  unfold sub at u
  rw [←List.all_append,List.take_append_drop] at u
  exact u

theorem swept : table.all test=true := by
  have h0 : (table.drop 0).all test=true :=
    append_range 0 4 batch0 <|
    append_range 4 9 batch4 <|
    append_range 13 6 batch13 <|
    append_range 19 4 batch19 <|
    append_range 23 7 batch23 <|
    append_range 30 8 batch30 <|
    append_range 38 9 batch38 <|
    append_range 47 4 batch47 <|
    append_range 51 5 batch51 <|
    append_range 56 7 batch56 <|
    append_range 63 4 batch63 <|
    append_range 67 8 batch67 <|
    append_range 75 11 batch75 <|
    append_range 86 10 batch86 <|
    append_range 96 13 batch96 <|
    append_range 109 12 batch109 <|
    append_range 121 11 batch121 <|
    append_range 132 14 batch132 <|
    append_range 146 7 batch146 <|
    append_range 153 6 batch153 <|
    append_range 159 13 batch159 <|
    append_range 172 10 batch172 <|
    append_range 182 19 batch182 <|
    append_range 201 9 batch201 <|
    append_range 210 6 batch210 <|
    append_range 216 14 batch216 <|
    append_range 230 10 batch230 <|
    append_range 240 14 batch240 <|
    append_range 254 21 batch254 <|
    append_range 275 14 batch275 <|
    append_range 289 10 batch289 <|
    append_range 299 16 batch299 <|
    append_range 315 11 batch315 <|
    append_range 326 15 batch326 <|
    append_range 341 9 batch341 <|
    append_range 350 20 batch350 <|
    append_range 370 20 batch370 <|
    append_range 390 12 batch390 <|
    append_range 402 22 batch402 <|
    append_range 424 13 batch424 <|
    append_range 437 9 batch437 <|
    append_range 446 4 batch446 <|
    append_range 450 9 batch450 <|
    append_range 459 13 batch459 <|
    append_range 472 9 batch472 <|
    append_range 481 7 batch481 <|
    append_range 488 11 batch488 <|
    append_range 499 5 batch499 <|
    append_range 504 9 batch504 <|
    append_range 513 5 batch513 <|
    append_range 518 7 batch518 <|
    append_range 525 7 batch525 <|
    append_range 532 13 batch532 <|
    last_range
  simpa only [List.drop_zero] using h0

#print axioms swept

def Allowed (f : Form) : Prop := (∃ a∈raw, asForm a=f) ∨ f=Y

theorem stable {f : Form} (hf : Allowed f) : label f∈cut ↔ label (upper f)∈cut := by
  rcases hf with ⟨a,ha,rfl⟩|rfl
  · rw [rows] at ha
    obtain ⟨e,he,h⟩ := List.mem_flatMap.mp ha
    exact keeps (List.all_eq_true.mp swept e he) (List.mem_map.mpr ⟨_,h,rfl⟩)
  · exact iff_of_true extra_inside.1 extra_inside.2

open private lift from Collatz.Community.Ledger.Original54HeightOneBook

/-- A free contact at any ancestor still has equal intercepts at this leaf. -/
theorem free {a d : ℕ} (h : d≤32) (addr : ∃ n, r=a+2^d*n)
    {f g : Form} (p : Match a d f g) : label f=label g := by
  obtain ⟨n,e⟩:=addr
  have m := lift p n
  have shift (u : Form) : value u r=value u a+u.s*2^d*n := by
    rw [e,value,value,Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc]
  have add (u : Form) : u.e+32=(32-d)+(u.e+d) := by omega
  unfold label
  rw [shift,shift,add f,add g,iterate_add_apply, m]
  exact (iterate_add_apply _ _ _ _).symm

theorem invariant {pool : Array Form} (used : ∀ i : Fin pool.size, Allowed pool[i])
    {a d : ℕ} (hd : d≤32) (addr : ∃ n, r=a+2^d*n)
    {p : List ℕ} {f g : Form}
    (ok : NativeUpperPathAPI.check pool a d g f p=true) :
    label f ∈ cut ↔ label g ∈ cut := by
  induction p generalizing f with
  | nil =>
    have hm : Match a d f g := of_decide_eq_true ok
    rw [free hd addr hm]
  | cons i w ih =>
    by_cases hi : i/2<pool.size
    · simp only [NativeUpperPathAPI.check,dite_eq_left hi,Bool.and_eq_true,decide_eq_true_eq] at ok
      have e (b : Bool) : label (side b pool[i/2])∈cut ↔ label (side (!b) pool[i/2])∈cut := by
        have y := stable (used ⟨i/2,hi⟩)
        cases b
        · exact y
        · exact y.symm
      rw [free hd addr ok.1]
      exact (e _).trans (ih ok.2)
    · simp [NativeUpperPathAPI.check,hi] at ok

theorem ancestors {pool : Array Form} (used : ∀ i : Fin pool.size, Allowed pool[i])
    {a d : ℕ} (hd : d≤32) (addr : ∃ n, r=a+2^d*n) (p : List ℕ) :
    NativeUpperPathAPI.check pool a d (upper buyer) buyer p=false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact separates.1 ((invariant used hd addr ok).mpr separates.2)

theorem no_word {pool : Array Form}
    (used : ∀ i : Fin pool.size, (∃ a∈raw, asForm a=pool[i]) ∨ pool[i]=Y) (p : List ℕ) :
    NativeUpperPathAPI.check pool 1768876032 32 (upper buyer) buyer p=false :=
  ancestors used (by decide : 32≤32) ⟨0,by decide⟩ p

theorem lower {pool : Array Form} (used : ∀ i : Fin pool.size, Allowed pool[i])
    {d : ℕ} (hd : d≤32) (p : List ℕ) :
    NativeUpperPathAPI.check pool (r%2^d) d (upper buyer) buyer p=false :=
  ancestors used hd ⟨r/2^d,(Nat.mod_add_div _ _).symm⟩ p

#print axioms no_word
#print axioms lower

open K24Offset (Item row)
open NativeUpperPathAPI (Q)
open Row314TwoFamilyIndependentFootprints (Shield)

def book : List Item := [
  ⟨3582,20,754,754,10647188266452973138738,11346476987588284514304,59,9⟩,
  ⟨9186,57,143,143,62385868749110206258,66483263599150104576,50,10⟩,
  ⟨10049,63,98,98,3465881597172789298,3693514644397228032,49,8⟩,
  ⟨13219,86,598,598,10953897393473703730,11673330234144325632,57,4⟩,
  ⟨31998,303,738,738,788680612335005881138,840479776858391445504,60,6⟩,
  ⟨35182,349,212,212,513463940315029810,547187354725515264,51,5⟩,
  ⟨41951,447,423,423,110908211108902638130,118192468620711297024,54,8⟩,
  ⟨41975,447,489,489,221816422218943205938,236384937241422594048,55,8⟩,
  ⟨50642,518,603,603,32861692180587909682,35019990702432976896,57,5⟩]

theorem checked : book.length=9 ∧ book.all K24One.clean=true := by decide +kernel

theorem frozen {v : Item} (hv : v∈book) :
    ∃ a∈raw, asForm a=v.form := by
  obtain ⟨t,eq⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked.2 v hv)
  have same : v.orig=v.used := by simpa using eq
  unfold K24Offset.test at t
  cases h : table[v.z]? with
  | none => simp [h] at t
  | some e =>
    rw [h] at t
    obtain ⟨bit,_,a,s,p,_⟩ := of_decide_eq_true t
    refine ⟨row e v.orig,?_,?_⟩
    · rw [rows]
      exact List.mem_flatMap.mpr ⟨e,List.mem_of_getElem? h,List.mem_map.mpr ⟨_,bit,rfl⟩⟩
    · rw [same,asForm,a,s,p,Item.form]

def forms := (book.map Item.form).toArray
def left : List ℕ := [10, 1, 2, 5, 9, 16, 15]
def right : List ℕ := [10, 1, 12, 6]

theorem member (i : Fin forms.size) : ∃ a∈raw, asForm a=forms[i] := by
  have t : forms[i.val] ∈ book.map Item.form := by
    simpa only [forms,List.mem_toArray] using Array.getElem_mem (xs:=forms) i.isLt
  obtain ⟨v,hv,e⟩ := List.mem_map.mp t
  obtain ⟨a,ha,he⟩ := frozen hv
  exact ⟨a,ha,he.trans e⟩

theorem children :
    NativeUpperPathAPI.check forms r 33 (upper buyer) buyer left=true ∧
    NativeUpperPathAPI.check forms (r+2^32) 33 (upper buyer) buyer right=true :=
  by decide +kernel

theorem upper_bound {u : ℕ} (addr : u%2^32=r) :
    ∃ p, NativeUpperPathAPI.check forms (u%2^33) 33 (upper buyer) buyer p=true := by
  have div : 2^32 ∣ (2:ℕ)^33 := by decide
  have a : u%2^33%2^32=r := by rw [Nat.mod_mod_of_dvd _ div,addr]
  have b := Nat.mod_lt u (by decide : 0<2^33)
  have c : u%2^33=r ∨ u%2^33=r+2^32 := by unfold r at *;omega
  rcases c with h|h
  · exact ⟨left,by rw [h];exact children.1⟩
  · exact ⟨right,by rw [h];exact children.2⟩

theorem funded {old : ℕ → ℕ} {K : ℕ} (pk : 0<K)
    (fee : Fee old K) (p1 : P1 old K) {P : ℕ → Prop} {u : ℕ}
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) :
    NativeUpperPathAPI.Wallet forms P u := by
  intro i
  obtain ⟨a,ha,h⟩:=member i
  obtain ⟨w,eq⟩:=K24Tenth.original ha
  rw [←h,←eq]
  exact ⟨(ticket w).1,affordable pk gates_valid fee p1 [w] sh below w (by simp)⟩

theorem paid {old : ℕ → ℕ} {K : ℕ} (pk : 0<K)
    (fee : Fee old K) (p1 : P1 old K) {P : ℕ → Prop} (inv : Inv P) {u : ℕ}
    (addr : u%2^32=r) (sh : Shield (B u))
    (below : Row314CommonRank.Below old P (B u)) : Q P (B u) := by
  obtain ⟨p,ok⟩:=upper_bound addr
  have e:=Nat.mod_add_div u (2^33)
  have bud : NativeUpperPathAPI.Wallet forms P (u%2^33+2^33*(u/2^33)) := by
    rw [e];exact funded pk fee p1 sh below
  have v := NativeUpperPathAPI.chain (f:=buyer) (g:=upper buyer) (r:=u%2^33) (h:=33)
    (path:=p) inv ok _ bud
  rw [e,NativeUpperPathAPI.upper_value (by decide : 0<buyer.a)] at v
  exact v

#print axioms children
#print axioms member
#print axioms upper_bound
#print axioms paid

def Works (u d : ℕ) : Prop := ∃ pool : Array Form, (∀ i : Fin pool.size, Allowed pool[i]) ∧
  ∃ p, NativeUpperPathAPI.check pool (u%2^d) d (upper buyer) buyer p=true

theorem minimum {u : ℕ} (addr : u%2^32=r) :
    Works u 33 ∧ ∀ d, Works u d → 33≤d := by
  refine ⟨⟨forms,fun i=>Or.inl (member i),upper_bound addr⟩,?_⟩
  rintro d ⟨pool,used,p,ok⟩
  by_contra! hl
  have hd : d≤32 := by omega
  have h : r%2^d=u%2^d := by rw [←addr,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hd)]
  have n := lower used hd p
  rw [h,ok] at n
  contradiction

open Row314CriticalOriginal (old)

theorem paid_old {P : ℕ → Prop} (inv : Inv P) {u : ℕ} (addr : u%2^32=r)
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) : Q P (B u) :=
  paid (Nat.succ_pos _) old_fee old_shield inv addr sh below

#print axioms paid_old
#print axioms minimum

end
end CollatzConjecture.K24Sharp
