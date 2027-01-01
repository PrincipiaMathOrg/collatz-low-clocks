import Collatz.Community.Ledger.K24Tenth

/-! A single external form Y joins all nineteen target addresses.
The preceding sections of the words use only actual raw rows. -/
namespace CollatzConjecture.K24One
open K24Tickets K24Arm K24Roundtrip
open K24Offset (Item row)
open NativeUpperPathAPI (Form Q value upper)
open Row314TwoFamilyIndependentFootprints (Shield)
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 80000
set_option Elab.async false

def entry := table.get ⟨303,by rw [table_length]; decide⟩
def g := entry.1.val
def n : ℕ := 96726394525
def Y : Form := ⟨2804197732737686590258,2988372539940947361792,65⟩

theorem coordinates :
    entry.2.1="b124416_42162" ∧ entry.2.2.1=0 ∧
    g.x=9824523058 ∧ g.m=28991029248 ∧ g.p=30 ∧ g.q=3 ∧
    g.x+g.m*n=Y.a ∧ g.m*2^35*3=Y.s ∧ g.p+35=Y.e ∧ g.q+1=4 ∧
    n=(A*Y.s-M*g.x)/(M*g.m)+1 ∧ M*g.x≤A*Y.s ∧
    Y.a<cap*A ∧ Y.s≤cap*M ∧ 60<Y.e := by decide +kernel

theorem licensed : ∃ w : Code, w.g=g ∧ w.form=Y ∧ w.P=65 ∧ w.Q=4 := by
  obtain ⟨_,_,_,_,_,_,a,s,p,q,_,_,pa,ps,_⟩ := coordinates
  have mem : g∈gates := entry.1.property
  obtain ⟨w,wg,wa,ws,wp,wq⟩ := K24Tickets.encode mem n 35 1
    (lt_of_eq_of_lt a pa) (le_trans s.le ps)
  refine ⟨w,wg,?_,wp.trans p,wq.trans q⟩
  rw [Code.form,wa.trans a,ws.trans s,wp.trans p]

def extra := licensed.choose
theorem ticket_Y : extra.g=g ∧ extra.form=Y ∧ extra.P=65 ∧ extra.Q=4 ∧ TicketOK extra :=
  ⟨licensed.choose_spec.1,licensed.choose_spec.2.1,licensed.choose_spec.2.2.1,
    licensed.choose_spec.2.2.2,ticket extra⟩

/-- Independent example at the same gate. Q=15 and b=3 are possible. -/
theorem beyond : ∃ w : Code, TicketOK w ∧ w.g=g ∧ w.P=48 ∧ w.Q=15 ∧
    w.a=g.x+g.m*((A*w.s-M*g.x)/(M*g.m)+3) ∧ M*g.x≤A*w.s := by
  have mem : g∈gates := entry.1.property
  obtain ⟨w,wg,wa,ws,wp,wq⟩ := K24Tickets.encode mem 130728077783 18 12
    (by decide +kernel) (by decide +kernel)
  refine ⟨w,ticket w,wg,?_,?_,?_,?_⟩
  · rw [wp];decide +kernel
  · rw [wq];decide +kernel
  · rw [wa,ws];decide +kernel
  · rw [ws];decide +kernel

theorem suffix6 : NativeUpperPathAPI.Match 0 6 Y (upper buyer) := by decide +kernel

def used : List Item := [
  ⟨3421,20,457,457,304274927313367858,324259173170675712,55,2⟩,
  ⟨7688,49,723,723,29210393049828569650,31128880624384868352,60,3⟩,
  ⟨7978,50,653,653,2434199420819047474,2594073385365405696,58,2⟩,
  ⟨8532,53,483,483,35934260399220119168818,38294359833110460235776,56,12⟩,
  ⟨8957,55,808,808,2366041836995280455986,2521439330575174336512,60,7⟩,
  ⟨9019,56,158,158,124771737498205139506,132966527198300209152,51,10⟩,
  ⟨9283,57,463,463,443632844438062718770,472769874482845188096,56,8⟩,
  ⟨10020,62,563,563,63883129599081031665970,68078861925529707085824,60,10⟩,
  ⟨10183,63,478,478,24646269135447928882,26264993026824732672,55,6⟩,
  ⟨11928,74,283,283,443632844437109678386,472769874482845188096,56,8⟩,
  ⟨13098,86,293,293,27727052777175895858,29548117155177824256,52,8⟩,
  ⟨18624,150,403,403,1369237174185714994,1459166279268040704,54,4⟩,
  ⟨18775,150,803,803,788680612328613963058,840479776858391445504,60,6⟩,
  ⟨19626,155,108,108,31192934374488517426,33241631799575052288,49,10⟩,
  ⟨19778,156,43,43,46789401561732776242,49862447699362578432,48,11⟩,
  ⟨20016,157,473,473,8215423045115756338,8754997675608244224,55,5⟩,
  ⟨20170,159,53,53,93578803123271661874,99724895398725156864,49,11⟩,
  ⟨20486,165,98,98,62385868748847776050,66483263599150104576,50,10⟩,
  ⟨21686,177,273,273,166362316664571917362,177288702931066945536,53,9⟩,
  ⟨21827,178,473,473,2661797066633150680882,2836619246897071128576,57,9⟩,
  ⟨22153,181,673,673,197170153083937087282,210119944214597861376,58,6⟩,
  ⟨23847,208,503,503,5989043399900600208178,6382393305518410039296,55,11⟩,
  ⟨24054,209,282,282,3080783641905858610,3283124128353091584,52,6⟩,
  ⟨24205,209,658,658,7302598262398257202,7782220156096217088,58,3⟩,
  ⟨24308,210,173,173,41590579166002768690,44322175732766736384,51,9⟩,
  ⟨24525,211,683,683,1183020918499634312242,1260719665287587168256,59,7⟩,
  ⟨24681,212,738,738,394340306166544771378,420239888429195722752,59,6⟩,
  ⟨26230,230,289,289,2245891274971810340914,2393397489569403764736,52,12⟩,
  ⟨26741,235,249,249,20213021474746293067570,21540577406124633882624,52,14⟩,
  ⟨27075,238,318,318,110908211109057303346,118192468620711297024,54,8⟩,
  ⟨27191,239,589,589,71868520799097930901810,76588719666220920471552,57,12⟩,
  ⟨27964,249,49,49,1263313842171643316530,1346286087882789617664,48,14⟩,
  ⟨28034,249,268,268,55454105554528651570,59096234310355648512,53,8⟩,
  ⟨28184,250,398,398,107802781198074860368690,114883079499331380707328,56,13⟩,
  ⟨28694,265,688,688,5323594133238264709426,5673238493794142257152,58,9⟩,
  ⟨31066,297,102,102,10397644791267508786,11080543933191684096,49,9⟩,
  ⟨31770,302,493,493,665449266653289648946,709154811724267782144,55,9⟩,
  ⟨31783,302,558,558,1330898533332860408626,1418309623448535564288,56,9⟩,
  ⟨34407,341,419,419,36969403714853718322,39397489540237099008,54,7⟩,
  ⟨34476,341,673,673,197170153083138525490,210119944214597861376,58,6⟩,
  ⟨35182,349,212,212,513463940315029810,547187354725515264,51,5⟩,
  ⟨40519,435,789,789,29210393050155993394,31128880624384868352,60,3⟩,
  ⟨42191,448,428,428,332724633329141434162,354577405862133891072,54,9⟩,
  ⟨42386,449,288,288,4491782549943409361458,4786794979138807529472,53,12⟩,
  ⟨45550,480,813,813,7098125510983634011954,7564317991725523009536,60,8⟩,
  ⟨46171,483,797,797,262893537442703118898,280159925619463815168,60,5⟩,
  ⟨47814,499,533,533,5476948696754440498,5836665117072162816,56,4⟩,
  ⟨48368,502,673,673,131446768722106572082,140079962809731907584,59,5⟩,
  ⟨48591,503,563,563,1183020918498959148082,1260719665287587168256,59,7⟩,
  ⟨48975,507,557,557,98585076441422444338,105059972107298930688,57,6⟩,
  ⟨50175,517,167,167,13863526374575026738,14774058577588912128,51,8⟩,
  ⟨50447,518,238,238,124771737497959698994,132966527198300209152,51,10⟩,
  ⟨50502,518,343,343,2053855761937502770,2188749418902061056,53,5⟩,
  ⟨50525,518,393,393,152137463923249714,162129586585337856,54,2⟩,
  ⟨50595,518,522,522,608549854576939570,648518346341351424,56,2⟩,
  ⟨50700,518,727,727,43815589573187899954,46693320936577302528,59,4⟩,
  ⟨50732,518,793,793,87631179148419699250,93386641873154605056,60,4⟩,
  ⟨51541,525,613,613,295755229625794578226,315179916321896792064,57,7⟩]
def clean (v : Item) := K24Offset.test v && Nat.beq v.orig v.used
theorem checked : used.length=58 ∧ used.all clean=true := by decide +kernel

theorem frozen {v : Item} (hv : v∈used) :
    ∃ e : Entry, table[v.z]?=some e ∧ row e v.orig∈raw ∧
      K24Barrier.asForm (row e v.orig)=v.form := by
  obtain ⟨test,eq⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked.2 v hv)
  have same : v.orig=v.used := by simpa using eq
  unfold K24Offset.test at test
  cases h : table[v.z]? with
  | none => simp [h] at test
  | some e =>
    rw [h] at test
    obtain ⟨bit,_,a,s,p,_⟩ := of_decide_eq_true test
    refine ⟨e,rfl,?_,?_⟩
    · rw [rows]
      exact List.mem_flatMap.mpr ⟨e,List.mem_of_getElem? h,List.mem_map.mpr ⟨_,bit,rfl⟩⟩
    · rw [same,K24Barrier.asForm,a,s,p,Item.form]

def tiny := used.map Item.form ++ [Y]
def port := tiny.toArray
def sections : List Leaf := [
  ⟨2803712,25,[80, 34, 32, 58, 65]⟩,
  ⟨6055936,24,[80, 86, 85, 62, 60, 56, 55, 113, 37, 38, 41, 114, 52, 50, 48, 79]⟩,
  ⟨2418688,22,[80, 45, 6, 25, 79]⟩,
  ⟨11200512,24,[4, 3, 74, 70, 111, 0, 101, 99, 109, 23, 31, 16, 14, 12, 10, 27, 29, 69, 67, 89]⟩,
  ⟨7006208,23,[47, 45, 91, 42]⟩,
  ⟨46282752,27,[80, 8, 42]⟩,
  ⟨20396032,25,[106, 104, 77, 82, 72]⟩,
  ⟨45561856,26,[80, 45, 20, 19, 94, 96, 93, 102]⟩]
def word (l : Leaf) := l.word ++ [117]
def fits (r d : ℕ) (l : Leaf) :=
  NativeUpperPathAPI.check port r d (upper buyer) buyer (word l)
def passes (l : Leaf) := (l.word.all fun c=>decide (c<116)) &&
  decide (22≤l.d ∧ l.d≤27 ∧ l.r<2^l.d) && fits l.r l.d l
def bridges (r : ℕ) := sections.any fun l => Nat.beq (r%2^l.d) l.r && fits r 34 l

theorem records : sections.length=8 ∧ sections.all passes=true := by decide +kernel
theorem nineteen : K24Tenth.targets.all bridges=true := by decide +kernel
theorem new_last : tiny[58]?=some Y := by
  rw [tiny,List.getElem?_append_right (by rw [List.length_map,checked.1])]
  rw [List.length_map,checked.1]
  rfl

theorem fixed {f : Form} (hf : f∈tiny) :
    (∃ r∈raw, K24Barrier.asForm r=f) ∨ f=Y := by
  rcases List.mem_append.mp hf with h|h
  · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp h
    obtain ⟨e,_,hr,hf⟩:=frozen hv
    exact Or.inl ⟨_,hr,hf⟩
  · exact Or.inr (List.mem_singleton.mp h)

theorem member (i : Fin port.size) : port[i]∈tiny := by
  change port[i.val] ∈ tiny
  simpa only [port,List.mem_toArray] using Array.getElem_mem (xs:=port) i.isLt

theorem escaped : ¬K24Barrier.Allowed Y := by
  intro hy
  have h : ∀ i : Fin port.size, K24Barrier.Allowed port[i] := by
    intro i
    rcases fixed (member i) with ⟨r,hr,e⟩|e
    · rw [←e];exact K24Barrier.original r hr
    · rwa [e]
  have b := List.all_eq_true.mp nineteen K24Barrier.r0 (List.mem_cons_self ..)
  obtain ⟨l,_,hl⟩:=List.any_eq_true.mp b
  have yes := (Bool.and_eq_true_iff.mp hl).2
  unfold fits at yes
  rw [(K24Barrier.impossible h _).1] at yes
  contradiction

theorem funded {old : ℕ → ℕ} {K : ℕ} (pk : 0<K)
    (fee : Fee old K) (p1 : P1 old K) {P : ℕ → Prop} {u : ℕ}
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) :
    NativeUpperPathAPI.Wallet port P u := by
  intro i
  have ready : ∃ w : Code, w.form=port[i] := by
    rcases fixed (member i) with ⟨r,hr,e⟩|e
    · rw [←e];exact K24Tenth.original hr
    · exact ⟨extra,ticket_Y.2.1.trans e.symm⟩
  obtain ⟨w,eq⟩:=ready
  rw [←eq]
  exact ⟨(ticket w).1,affordable pk gates_valid fee p1 [w] sh below w (by simp)⟩

theorem join {old : ℕ → ℕ} {K : ℕ} (pk : 0<K)
    (fee : Fee old K) (p1 : P1 old K) {P : ℕ → Prop} (inv : Inv P) {u : ℕ}
    {l : Leaf} {d : ℕ} (ok : fits (u%2^d) d l=true)
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) : Q P (B u) := by
  have e := Nat.mod_add_div u (2^d)
  have bud : NativeUpperPathAPI.Wallet port P (u%2^d+2^d*(u/2^d)) := by
    rw [e]
    exact funded pk fee p1 sh below
  have v := NativeUpperPathAPI.chain (f:=buyer) (g:=upper buyer) (r:=u%2^d) (h:=d)
    (path:=word l) inv ok _ bud
  rw [e,NativeUpperPathAPI.upper_value (by decide : 0<buyer.a)] at v
  exact v

theorem parent {old : ℕ → ℕ} {K : ℕ} (pk : 0<K)
    (fee : Fee old K) (p1 : P1 old K) {P : ℕ → Prop} (inv : Inv P) {u : ℕ}
    {l : Leaf} (hl : l∈sections) (addr : u%2^l.d=l.r)
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) : Q P (B u) := by
  have v := List.all_eq_true.mp records.2 _ hl
  apply join pk fee p1 inv (l:=l) (d:=l.d) _ sh below
  rw [addr]
  exact (Bool.and_eq_true_iff.mp v).2

theorem all_cases {old : ℕ → ℕ} {K : ℕ} (pk : 0<K)
    (fee : Fee old K) (p1 : P1 old K) {P : ℕ → Prop} (inv : Inv P) {u : ℕ}
    (addr : u%2^34∈K24Tenth.targets)
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) : Q P (B u) := by
  have b := List.all_eq_true.mp nineteen _ addr
  obtain ⟨l,_,hl⟩:=List.any_eq_true.mp b
  exact join pk fee p1 inv (l:=l) (d:=34) (Bool.and_eq_true_iff.mp hl).2 sh below

open Row314CriticalOriginal (old)
open Row314CostedPointed (K)

theorem parent_old {P : ℕ → Prop} (inv : Inv P) {u : ℕ}
    {l : Leaf} (hl : l∈sections) (addr : u%2^l.d=l.r)
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) : Q P (B u) :=
  parent (Nat.succ_pos _) old_fee old_shield inv hl addr sh below

theorem all_old {P : ℕ → Prop} (inv : Inv P) {u : ℕ}
    (addr : u%2^34 ∈ K24Tenth.targets) (sh : Shield (B u))
    (below : Row314CommonRank.Below old P (B u)) : Q P (B u) :=
  all_cases (Nat.succ_pos _) old_fee old_shield inv addr sh below

#print axioms parent_old
#print axioms all_old
#print axioms escaped
#print axioms all_cases
#print axioms parent
end
end CollatzConjecture.K24One
