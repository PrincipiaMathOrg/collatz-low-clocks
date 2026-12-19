import Collatz.Community.Ledger.K24One

/-! A depth-30 obstruction and twelve depth-31 repairs with the 53,357 originals
and two additional forms Y and Z. No assumptions about the path length. -/
namespace CollatzConjecture.K24Dozen
open Function K24Tickets K24Arm K24Roundtrip K24Lanes
open NativeUpperPathAPI (Form value upper side Match)
open K24Barrier (input out sizeOk asForm padding)
open K24One (Y)
noncomputable section
set_option maxRecDepth 80000
set_option maxHeartbeats 80000000
set_option Elab.async false

def entry := table.get ⟨302,by rw [table_length]; decide⟩
def g := entry.1.val
def n : ℕ := 96726394525
def Z : Form := ⟨29911442482713485251378,31875973759370105192448,70⟩

theorem coordinates :
    entry.2.1="b124416_113842" ∧ entry.2.2.1=3 ∧
    g.x=282956534578 ∧ g.m=309237645312 ∧ g.p=35 ∧ g.q=2 ∧
    g.x+g.m*n=Z.a ∧ g.m*2^35*3=Z.s ∧ g.p+35=Z.e ∧ g.q+1=3 ∧
    n=(A*Z.s-M*g.x)/(M*g.m)+2 ∧ M*g.x≤A*Z.s ∧
    Z.a<cap*A ∧ Z.s≤cap*M ∧ 60<Z.e := by decide +kernel

theorem licensed : ∃ w : Code, w.g=g ∧ w.form=Z ∧ w.P=70 ∧ w.Q=3 := by
  obtain ⟨_,_,_,_,_,_,a,s,p,q,_,_,pa,ps,_⟩ := coordinates
  have mem : g∈gates := entry.1.property
  obtain ⟨w,wg,wa,ws,wp,wq⟩ := K24Tickets.encode mem n 35 1
    (lt_of_eq_of_lt a pa) (le_trans s.le ps)
  refine ⟨w,wg,?_,wp.trans p,wq.trans q⟩
  rw [Code.form,wa.trans a,ws.trans s,wp.trans p]

def extra := licensed.choose
theorem ticket_Z : extra.g=g ∧ extra.form=Z ∧ extra.P=70 ∧ extra.Q=3 ∧ TicketOK extra :=
  ⟨licensed.choose_spec.1,licensed.choose_spec.2.1,licensed.choose_spec.2.2.1,
    licensed.choose_spec.2.2.2,ticket extra⟩

theorem relation (u : ℕ) : 3*value Z u=32*value Y u+534484865878 := by
  have a : 3*Z.a=32*Y.a+534484865878 := by decide +kernel
  have s : 3*Z.s=32*Y.s := by decide +kernel
  rw [value,value,mul_add,mul_add (32:ℕ),←mul_assoc,←mul_assoc 32 Y.s,a,s]
  ac_rfl

def r : ℕ := 194701312
def cut : List ℕ := [535704719643998275270, 535704719643998275271, 4821342476795984477420, 4821342476795984477423, 4821342476795984477558, 14464027430387953431920, 14464027430387953432232, 14464027430387953432255, 14464027430387953432256, 14464027430387953432258, 14464027430387953432277, 14464027430387953432334, 43392082291163860296262, 43392082291163860296278, 43392082291163860298125, 130176246873491580890255, 130176246873491580890296, 130176246873491580890960, 390528740620474742670767, 390528740620474742675809, 390528740620474742677594, 1171586221861424228011957, 1171586221861424228012020, 1171586221861424228012243, 3514758665584272683998285, 3514758665584272684048911, 3514758665584272684136763, 10544275996752818052113413, 10544275996752818052410291, 10544275996752818052416081, 31632827990258454155564804, 31632827990258454155608819, 31632827990258454156324422, 31632827990258454156324508, 31632827990258454156338698, 31632827990258454156340240, 31632827990258454156502703, 31632827990258454156740207, 31632827990258454156933677, 284695451912326087400478353, 284695451912326087406919766, 284695451912326087407070244, 284695451912326087410121277, 284695451912326087415234162, 854086355736978262201441285, 854086355736978262220954957, 854086355736978262225572758, 854086355736978262237209245, 2562259067210934786600748880, 7686777201632804360030154749, 69180994814695239238316311274, 207542984444085717719641571404, 622628953332257153159076163366]

def label (f : Form) := shortcutStep^[f.e+30] (value f r)
def block (e : Entry) := (group e).map asForm
def test (e : Entry) :=
  let xs := block e
  xs.all sizeOk && Nat.beq (flags 90 cut (input r) xs) (flags 90 cut (out r) xs)
def sub (i n : ℕ) := ((table.drop i).take n).all test

theorem separates : label buyer ∉ cut ∧ label (upper buyer) ∈ cut := by decide +kernel
theorem extra_inside : label Y ∈ cut ∧ label (upper Y) ∈ cut := by decide +kernel
theorem outside_Z : label Z ∉ cut ∧ label (upper Z) ∉ cut := by decide +kernel
theorem height : ∀ c∈cut, c<H := by decide +kernel
theorem count : cut.length=53 ∧ cut.Nodup := by decide +kernel
theorem address : r<2^30 ∧ r%4096=2048 ∧ r+2^30=1268443136 := by decide +kernel

theorem small {f : Form} (h : sizeOk f=true) :
    (input r f+1)*2^90≤2^239 ∧ (out r f+1)*2^90≤2^239 := by
  have b := K24Barrier.small h (show r≤K24Barrier.r0 by decide)
  exact ⟨le_trans (Nat.mul_le_mul_left _ (by decide : 2^90≤2^94)) b.1,
    le_trans (Nat.mul_le_mul_left _ (by decide : 2^90≤2^94)) b.2⟩

theorem pad {e : ℕ} (he : e≤60) (a : ℕ) :
    shortcutStep^[90] (2^(60-e)*a)=shortcutStep^[e+30] a := by
  rw [show 90=e+30+(60-e) by omega,iterate_add_apply,padding]

theorem keeps {e : Entry} (ok : test e=true) {f : Form} (hf : f∈block e) :
    label f∈cut ↔ label (upper f)∈cut := by
  obtain ⟨size,eq⟩:=Bool.and_eq_true_iff.mp ok
  have same : flags 90 cut (input r) (block e)=flags 90 cut (out r) (block e) :=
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

def Allowed (f : Form) : Prop := (∃ a∈raw, asForm a=f) ∨ f=Y ∨ f=Z

theorem stable {f : Form} (hf : Allowed f) : label f∈cut ↔ label (upper f)∈cut := by
  rcases hf with ⟨a,ha,rfl⟩|rfl|rfl
  · rw [rows] at ha
    obtain ⟨e,he,h⟩ := List.mem_flatMap.mp ha
    exact keeps (List.all_eq_true.mp swept e he) (List.mem_map.mpr ⟨_,h,rfl⟩)
  · exact iff_of_true extra_inside.1 extra_inside.2
  · exact iff_of_false outside_Z.1 outside_Z.2

open private lift from Collatz.Community.Ledger.Original54HeightOneBook

/-- A free contact at any ancestor still has equal intercepts at this leaf. -/
theorem free {a d : ℕ} (h : d≤30) (addr : ∃ n, r=a+2^d*n)
    {f g : Form} (p : Match a d f g) : label f=label g := by
  obtain ⟨n,e⟩:=addr
  have m := lift p n
  have shift (u : Form) : value u r=value u a+u.s*2^d*n := by
    rw [e,value,value,Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc]
  have add (u : Form) : u.e+30=(30-d)+(u.e+d) := by omega
  unfold label
  rw [shift,shift,add f,add g,iterate_add_apply, m]
  exact (iterate_add_apply _ _ _ _).symm

theorem invariant {pool : Array Form} (used : ∀ i : Fin pool.size, Allowed pool[i])
    {a d : ℕ} (hd : d≤30) (addr : ∃ n, r=a+2^d*n)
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
    {a d : ℕ} (hd : d≤30) (addr : ∃ n, r=a+2^d*n) (p : List ℕ) :
    NativeUpperPathAPI.check pool a d (upper buyer) buyer p=false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact separates.1 ((invariant used hd addr ok).mpr separates.2)

theorem no_word {pool : Array Form}
    (used : ∀ i : Fin pool.size, (∃ a∈raw, asForm a=pool[i]) ∨ pool[i]=Y ∨ pool[i]=Z) (p : List ℕ) :
    NativeUpperPathAPI.check pool 194701312 30 (upper buyer) buyer p=false :=
  ancestors used (by decide : 30≤30) ⟨0,by decide⟩ p

theorem lower {pool : Array Form} (used : ∀ i : Fin pool.size, Allowed pool[i])
    {d : ℕ} (hd : d≤30) (p : List ℕ) :
    NativeUpperPathAPI.check pool (r%2^d) d (upper buyer) buyer p=false :=
  ancestors used hd ⟨r/2^d,(Nat.mod_add_div _ _).symm⟩ p

#print axioms no_word
#print axioms lower

open K24Offset (Item row)
open NativeUpperPathAPI (Q)
open Row314TwoFamilyIndependentFootprints (Shield)

def book : List Item := [
  ⟨5853,35,753,753,10647188266531528848178,11346476987588284514304,59,9⟩,
  ⟨5940,36,338,338,3992695600022030683954,4254928870345606692864,56,10⟩,
  ⟨6017,37,118,118,6931763194482692146,7387029288794456064,50,8⟩,
  ⟨6270,38,798,798,262893537450010250290,280159925619463815168,60,5⟩,
  ⟨7669,49,673,673,131446768730201272882,140079962809731907584,59,5⟩,
  ⟨8020,50,728,728,43815589574399329330,46693320936577302528,59,4⟩,
  ⟨8872,55,558,558,1330898533340223195442,1418309623448535564288,56,9⟩,
  ⟨12372,77,368,368,47912347199598095535922,51059146444147280314368,58,11⟩,
  ⟨13262,86,723,723,14605196524743020338,15564440312192434176,59,3⟩,
  ⟨13283,86,789,789,29210393049518296882,31128880624384868352,60,3⟩,
  ⟨24205,209,658,658,7302598262398257202,7782220156096217088,58,3⟩,
  ⟨25133,215,618,618,887265688879702453042,945539748965690376192,57,8⟩,
  ⟨31935,303,503,503,147877614813548270386,157589958160948396032,56,7⟩,
  ⟨32604,316,478,478,24646269135456073522,26264993026824732672,55,6⟩,
  ⟨35182,349,212,212,513463940315029810,547187354725515264,51,5⟩,
  ⟨37756,392,783,783,9736797684724003378,10376293541461622784,60,2⟩,
  ⟨50434,518,217,217,1540391820942152242,1641562064176545792,51,6⟩,
  ⟨50574,518,478,478,24646269135533937202,26264993026824732672,55,6⟩,
  ⟨50671,518,662,662,21907794786779959858,23346660468288651264,58,4⟩,
  ⟨51541,525,613,613,295755229625794578226,315179916321896792064,57,7⟩]

theorem checked : book.length=20 ∧ book.all K24One.clean=true := by decide +kernel

theorem frozen {b : List Item} (hc : b.all K24One.clean=true) {v : Item} (hv : v∈b) :
    ∃ a∈raw, asForm a=v.form := by
  obtain ⟨t,eq⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc v hv)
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


def tiny := book.map Item.form ++ [Z]
def forms := tiny.toArray
def sections : List Leaf := [
  ⟨20105216,31,[28, 40]⟩,
  ⟨87177216,31,[28, 33, 36, 10, 41, 22]⟩,
  ⟨158263296,31,[21, 40, 34]⟩,
  ⟨695134208,31,[21, 40, 34]⟩,
  ⟨1005729792,31,[6, 5, 3, 13, 19, 35, 41, 22]⟩,
  ⟨1093847040,31,[28, 40]⟩,
  ⟨1148401664,31,[30, 9, 19, 17, 41, 22]⟩,
  ⟨1160919040,31,[28, 26, 39, 41, 22]⟩,
  ⟨1232005120,31,[21, 40, 34]⟩,
  ⟨1697789952,31,[28, 0, 39, 41, 22]⟩,
  ⟨1768876032,31,[21, 40, 34]⟩,
  ⟨1823401984,31,[21, 14, 25, 40, 34]⟩]
def targets : List ℕ := [20105216, 87177216, 158263296, 695134208, 1005729792, 1093847040, 1148401664, 1160919040, 1232005120, 1697789952, 1768876032, 1823401984]

def ok (l : Leaf) :=
  decide (l.d=31 ∧ l.r<2^31 ∧ l.r%4096=2048) &&
  Nat.beq (l.word.filter fun c => c/2==20).length 1 &&
  NativeUpperPathAPI.check forms l.r 31 (upper buyer) buyer l.word

theorem twelve :
    sections.length=12 ∧ sections.map Leaf.r=targets ∧ targets.Nodup ∧
    (sections.flatMap Leaf.word).length=51 ∧ sections.all ok=true := by decide +kernel

theorem last : tiny[20]?=some Z := by
  have h : (book.map Item.form).length=20 := by rw [List.length_map,checked.1]
  rw [tiny,List.getElem?_append_right (by omega),h];rfl

theorem member (i : Fin forms.size) : (∃ a∈raw, asForm a=forms[i]) ∨ forms[i]=Z := by
  have t : forms[i.val] ∈ tiny := by
    simpa only [forms,List.mem_toArray] using Array.getElem_mem (xs:=forms) i.isLt
  rcases List.mem_append.mp t with h|h
  · obtain ⟨v,hv,e⟩:=List.mem_map.mp h
    obtain ⟨a,ha,he⟩:=frozen checked.2 hv
    exact Or.inl ⟨a,ha,he.trans e⟩
  · exact Or.inr (List.mem_singleton.mp h)

theorem paths {v : ℕ} (hv : v∈targets) :
    ∃ p : List ℕ, (p.filter fun c => c/2==20).length=1 ∧
      NativeUpperPathAPI.check forms v 31 (upper buyer) buyer p=true := by
  rw [←twelve.2.1] at hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  have h := List.all_eq_true.mp twelve.2.2.2.2 l hl
  simp only [ok,Bool.and_eq_true] at h
  exact ⟨l.word,by simpa using h.1.2,h.2⟩

theorem funded {pool : Array Form}
    (mem : ∀ i : Fin pool.size, (∃ a∈raw, asForm a=pool[i]) ∨ pool[i]=Z)
    {old : ℕ → ℕ} {K : ℕ} (pk : 0<K)
    (fee : Fee old K) (p1 : P1 old K) {P : ℕ → Prop} {u : ℕ}
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) :
    NativeUpperPathAPI.Wallet pool P u := by
  intro i
  have ready : ∃ w : Code, w.form=pool[i] := by
    rcases mem i with ⟨a,ha,h⟩|e
    · rw [←h];exact K24Tenth.original ha
    · exact ⟨extra,ticket_Z.2.1.trans e.symm⟩
  obtain ⟨w,eq⟩:=ready
  rw [←eq]
  exact ⟨(ticket w).1,affordable pk gates_valid fee p1 [w] sh below w (by simp)⟩

theorem paid {old : ℕ → ℕ} {K : ℕ} (pk : 0<K)
    (fee : Fee old K) (p1 : P1 old K) {P : ℕ → Prop} (inv : Inv P) {u : ℕ}
    (addr : u%2^31∈targets) (sh : Shield (B u))
    (below : Row314CommonRank.Below old P (B u)) : Q P (B u) := by
  obtain ⟨p,_,hp⟩:=paths addr
  have e:=Nat.mod_add_div u (2^31)
  have bud : NativeUpperPathAPI.Wallet forms P (u%2^31+2^31*(u/2^31)) := by
    rw [e];exact funded member pk fee p1 sh below
  have v := NativeUpperPathAPI.chain (f:=buyer) (g:=upper buyer) (r:=u%2^31) (h:=31)
    (path:=p) inv hp _ bud
  rw [e,NativeUpperPathAPI.upper_value (by decide : 0<buyer.a)] at v
  exact v

#print axioms ticket_Z
#print axioms relation
#print axioms twelve
#print axioms last
#print axioms member
#print axioms paths
#print axioms paid

def stock : List Item := [
  ⟨126,0,618,618,887265688883699075122,945539748965690376192,57,8⟩,
  ⟨1453,7,383,383,5989043399964968701234,6382393305518410039296,55,11⟩,
  ⟨3360,20,358,358,55454105555231191858,59096234310355648512,53,8⟩,
  ⟨4649,26,598,598,10953897395265169714,11673330234144325632,57,4⟩,
  ⟨5253,30,663,663,21907794790530339634,23346660468288651264,58,4⟩,
  ⟨7480,49,223,223,374315212497268912690,398899581594900627456,51,11⟩,
  ⟨7688,49,723,723,29210393049828569650,31128880624384868352,60,3⟩,
  ⟨7740,50,108,108,31192934374772409394,33241631799575052288,49,10⟩,
  ⟨7978,50,653,653,2434199420819047474,2594073385365405696,58,2⟩,
  ⟨8050,50,793,793,87631179149631128626,93386641873154605056,60,4⟩,
  ⟨8127,51,128,128,1684418456232244654642,1795048117177052823552,50,13⟩,
  ⟨8387,52,533,533,23956173599747479533874,25529573222073640157184,57,11⟩,
  ⟨8532,53,483,483,35934260399220119168818,38294359833110460235776,56,12⟩,
  ⟨8590,53,643,643,95824694398989918136114,102118292888294560628736,59,11⟩,
  ⟨10407,64,158,158,1684418456213547346738,1795048117177052823552,50,13⟩,
  ⟨10815,66,443,443,8983565099909042134834,9573589958277615058944,54,12⟩,
  ⟨10902,66,698,698,47912347198963124526898,51059146444147280314368,58,11⟩,
  ⟨12372,77,368,368,47912347199598095535922,51059146444147280314368,58,11⟩,
  ⟨12771,84,258,258,998173899991626990130,1063732217586401673216,54,10⟩,
  ⟨12989,85,798,798,262893537446354433586,280159925619463815168,60,5⟩,
  ⟨13283,86,789,789,29210393049518296882,31128880624384868352,60,3⟩,
  ⟨18775,150,803,803,788680612328613963058,840479776858391445504,60,6⟩,
  ⟨24205,209,658,658,7302598262398257202,7782220156096217088,58,3⟩,
  ⟨25133,215,618,618,887265688879702453042,945539748965690376192,57,8⟩,
  ⟨31109,297,367,367,499086949984918094386,531866108793200836608,53,10⟩,
  ⟨31199,297,742,742,1183020918482339414578,1260719665287587168256,59,7⟩,
  ⟨31770,302,493,493,665449266653289648946,709154811724267782144,55,9⟩,
  ⟨31783,302,558,558,1330898533332860408626,1418309623448535564288,56,9⟩,
  ⟨31935,303,503,503,147877614813548270386,157589958160948396032,56,7⟩,
  ⟨35182,349,212,212,513463940315029810,547187354725515264,51,5⟩,
  ⟨46208,484,78,78,42788661700741426,45598946227126272,49,4⟩,
  ⟨46389,484,606,606,98585076540196145458,105059972107298930688,57,6⟩,
  ⟨46505,485,513,513,591510459351049518898,630359832643793584128,58,7⟩,
  ⟨46671,488,613,613,65723384372338833202,70039981404865953792,58,5⟩,
  ⟨46786,489,508,508,98585076558508249906,105059972107298930688,57,6⟩,
  ⟨47604,499,28,28,577646932866255154,615585774066204672,48,7⟩,
  ⟨48016,500,523,523,2661797066647703777074,2836619246897071128576,57,9⟩,
  ⟨48102,501,238,238,26950695299808000742450,28720769874832845176832,54,13⟩,
  ⟨50574,518,478,478,24646269135533937202,26264993026824732672,55,6⟩,
  ⟨50599,518,532,532,5476948696672014898,5836665117072162816,56,4⟩]
def parents : List Leaf := [
  ⟨145408,20,[60, 64, 66, 69, 8, 6, 4, 2, 1, 14, 11, 74, 73, 71, 41, 77, 81, 46]⟩,
  ⟨3328000,22,[58, 53, 7, 9, 68, 67, 65, 61, 16, 13, 54, 19, 39, 37, 80]⟩,
  ⟨7550976,25,[58, 78, 51, 63, 48, 32, 28, 24, 43, 30, 26, 22, 20, 81, 46]⟩,
  ⟨24045568,25,[45, 80, 76]⟩,
  ⟨212789248,28,[45, 34, 57, 80, 76]⟩]
def wallet := (stock.map Item.form ++ [Z]).toArray
def works (l : Leaf) :=
  decide (20≤l.d ∧ l.d≤28 ∧ l.r<2^l.d ∧ l.r%4096=2048) &&
  Nat.beq (l.word.filter fun c => c/2==40).length 1 &&
  NativeUpperPathAPI.check wallet l.r l.d (upper buyer) buyer l.word

theorem inventory : stock.length=40 ∧ stock.all K24One.clean=true := by decide +kernel
theorem five : parents.length=5 ∧ parents.all works=true := by decide +kernel
theorem contain : (targets.all fun x => parents.any fun l => x%2^l.d==l.r)=true :=
  by decide +kernel

theorem originals (i : Fin wallet.size) : (∃ a∈raw, asForm a=wallet[i]) ∨ wallet[i]=Z := by
  have t : wallet[i.val] ∈ stock.map Item.form ++ [Z] := by
    simpa only [wallet,List.mem_toArray] using Array.getElem_mem (xs:=wallet) i.isLt
  rcases List.mem_append.mp t with h|h
  · obtain ⟨v,hv,e⟩:=List.mem_map.mp h
    obtain ⟨a,ha,he⟩:=frozen inventory.2 hv
    exact Or.inl ⟨a,ha,he.trans e⟩
  · exact Or.inr (List.mem_singleton.mp h)

theorem broad {old : ℕ → ℕ} {K : ℕ} (pk : 0<K)
    (fee : Fee old K) (p1 : P1 old K) {P : ℕ → Prop} (inv : Inv P) {u : ℕ}
    {l : Leaf} (hl : l∈parents) (addr : u%2^l.d=l.r)
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) : Q P (B u) := by
  have hp := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp five.2 l hl)).2
  rw [←addr] at hp
  have e:=Nat.mod_add_div u (2^l.d)
  have bud : NativeUpperPathAPI.Wallet wallet P (u%2^l.d+2^l.d*(u/2^l.d)) := by
    rw [e];exact funded originals pk fee p1 sh below
  have v := NativeUpperPathAPI.chain (f:=buyer) (g:=upper buyer) (r:=u%2^l.d) (h:=l.d)
    (path:=l.word) inv hp _ bud
  rw [e,NativeUpperPathAPI.upper_value (by decide : 0<buyer.a)] at v
  exact v

#print axioms five
#print axioms contain
open Row314CriticalOriginal (old)

theorem paid_old {P : ℕ → Prop} (inv : Inv P) {u : ℕ} (addr : u%2^31∈targets)
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) : Q P (B u) :=
  paid (Nat.succ_pos _) old_fee old_shield inv addr sh below

theorem broad_old {P : ℕ → Prop} (inv : Inv P) {u : ℕ}
    {l : Leaf} (hl : l∈parents) (addr : u%2^l.d=l.r)
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) : Q P (B u) :=
  broad (Nat.succ_pos _) old_fee old_shield inv hl addr sh below

#print axioms broad_old
#print axioms paid_old
#print axioms broad

end
end CollatzConjecture.K24Dozen
