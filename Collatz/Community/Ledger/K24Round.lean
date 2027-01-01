import Collatz.Community.Ledger.K24Arm
namespace CollatzConjecture.K24Roundtrip
open K24Tickets K24Arm
noncomputable section
set_option maxRecDepth 80000
set_option maxHeartbeats 30000000
set_option Elab.async false

abbrev Entry := License × (String × ℕ × ℕ)
def table : List Entry := gates.attach.zip masks
def name (e : Entry) := (e.2.1,e.2.2.1)
def keys := table.map name

theorem table_length : table.length=545 := by
  rw [table,List.length_zip,List.length_attach,gate_count,mask_count]
  rfl


def slot (s : String) := s.toList.foldl (fun a c => 128*a+c.toNat) 0 % 739
def bookCode : ℕ := 0x10802f00000000000011000001a00000000000000001800066000000001e800000000000000000002000000000000000000000310000000000000000000000000000000000042019000000000000000000000000000000000000000000000000000009c0000000000000008000000000090000000000800340000000000000000000000000000000000000000000000000100000070000000000a00000000000000d8a8b0118000000000000000003cec000408c0000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000c0000000000000000000940000001f800000000000000000b80000000041000000000000000001a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e40000000000000000000dc00000000000058e800001c000000000000000000000000000022000002d00000000000026010c000000000000a800000a40130000000000000000014000000000000000000000000000000000000000000000000000001cb808800000000000000000000000000000000000000000000000000001800000000001d000000000000000000000001f4e9510000000006c01f00000000000000000000000000000048000000182c00000000000000000000000000006800000000000000000000000000000000000000000070000000000000000000064000000000000000000000045002800000000007c000400000000000000078000000000a0000000509f3a6cc972a4c88e0048000000000000000000000000000000001580
def stamp (p : String × ℕ) := 256*((bookCode >>> (7*slot p.1)) % 128) + p.2
def increasing : List ℕ → ℕ → Bool
  | [], _ => true
  | z::zs, t => Nat.ble t z && increasing zs (z+1)

theorem distinct (xs : List ℕ) (t : ℕ) (h : increasing xs t=true) :
    xs.Nodup ∧ ∀ z∈xs, t≤z := by
  induction xs generalizing t with
  | nil => simp
  | cons y ys ih =>
    rw [increasing,Bool.and_eq_true] at h
    have ty := Nat.le_of_ble_eq_true h.1
    obtain ⟨nd,all⟩ := ih (y+1) h.2
    constructor
    · exact List.nodup_cons.mpr ⟨fun mem => Nat.not_succ_le_self y (all y mem),nd⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|mem
      · exact ty
      · exact ty.trans ((Nat.le_succ _).trans (all z mem))


def ranked : List ℕ → ℕ → ℕ → Bool
  | [], t, u => Nat.ble t u
  | z::zs, t, u => Nat.ble t z && ranked zs (z+1) u

theorem prepend (xs ys : List ℕ) (t u : ℕ) (h : ranked xs t u=true)
    (ok : increasing ys u=true) : increasing (xs++ys) t=true := by
  induction xs generalizing t with
  | nil =>
    have le := Nat.le_of_ble_eq_true (show Nat.ble t u=true from h)
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [increasing,Bool.and_eq_true] at ok
      rw [List.nil_append,increasing,Bool.and_eq_true]
      exact ⟨Nat.ble_eq.mpr (le.trans (Nat.le_of_ble_eq_true ok.1)),ok.2⟩
  | cons x xs ih =>
    rw [ranked,Bool.and_eq_true] at h
    rw [List.cons_append,increasing,Bool.and_eq_true]
    exact ⟨h.1, ih _ h.2⟩

def later (i : ℕ) := (keys.drop i).map stamp
def run (i n : ℕ) := ((keys.drop i).take n).map stamp
theorem extend (i n t u : ℕ) (h : ranked (run i n) t u=true)
    (ok : increasing (later (i+n)) u=true) : increasing (later i) t=true := by
  have e := prepend _ _ _ _ h ok
  unfold run later at e
  rw [←List.map_append,←List.drop_drop,List.take_append_drop] at e
  exact e
theorem g0 : ranked (run 0 30) 0 517=true := by decide +kernel
theorem g30 : ranked (run 30 30) 517 1797=true := by decide +kernel
theorem g60 : ranked (run 60 30) 1797 3332=true := by decide +kernel
theorem g90 : ranked (run 90 30) 3332 3843=true := by decide +kernel
theorem g120 : ranked (run 120 30) 3843 4864=true := by decide +kernel
theorem g150 : ranked (run 150 30) 4864 5646=true := by decide +kernel
theorem g180 : ranked (run 180 30) 5646 6657=true := by decide +kernel
theorem g210 : ranked (run 210 30) 6657 7946=true := by decide +kernel
theorem g240 : ranked (run 240 30) 7946 8707=true := by decide +kernel
theorem g270 : ranked (run 270 30) 8707 9729=true := by decide +kernel
theorem g300 : ranked (run 300 30) 9729 10753=true := by decide +kernel
theorem g330 : ranked (run 330 30) 10753 12042=true := by decide +kernel
theorem g360 : ranked (run 360 30) 12042 12803=true := by decide +kernel
theorem g390 : ranked (run 390 30) 12803 14088=true := by decide +kernel
theorem g420 : ranked (run 420 30) 14088 15874=true := by decide +kernel
theorem g450 : ranked (run 450 30) 15874 16384=true := by decide +kernel
theorem g480 : ranked (run 480 30) 16384 17163=true := by decide +kernel
theorem g510 : ranked (run 510 30) 17163 20224=true := by decide +kernel
theorem g540 : ranked (run 540 30) 20224 22000=true := by decide +kernel

theorem increasing_table : increasing (keys.map stamp) 0=true := by
  have endok : later 570=[] := by
    rw [later,List.drop_eq_nil_of_le (by rw [keys,List.length_map,table_length];decide)]
    rfl
  have first : later 0=keys.map stamp := by rw [later,List.drop_zero]
  rw [←first]
  apply extend 0 30 0 517 g0
  apply extend 30 30 _ _ g30
  apply extend 60 30 _ _ g60
  apply extend 90 30 _ _ g90
  apply extend 120 30 _ _ g120
  apply extend 150 30 _ _ g150
  apply extend 180 30 _ _ g180
  apply extend 210 30 _ _ g210
  apply extend 240 30 _ _ g240
  apply extend 270 30 _ _ g270
  apply extend 300 30 _ _ g300
  apply extend 330 30 _ _ g330
  apply extend 360 30 _ _ g360
  apply extend 390 30 _ _ g390
  apply extend 420 30 _ _ g420
  apply extend 450 30 _ _ g450
  apply extend 480 30 _ _ g480
  apply extend 510 30 _ _ g510
  apply extend 540 30 _ _ g540
  change increasing (later 570) _=true
  rw [endok]
  rfl

theorem unique_keys : keys.Nodup :=
  List.Nodup.of_map stamp (distinct _ 0 increasing_table).1
theorem find {i : ℕ} (hi : i<table.length) : keys.idxOf (name table[i])=i := by
  have h : i<keys.length := by rw [keys,List.length_map];exact hi
  have f := unique_keys.idxOf_getElem i h
  have eq : keys[i] = name table[i] := List.getElem_map name
  rw [eq] at f
  exact f

def suffix (i : ℕ) := (table.drop (i*20)).flatMap group
theorem split_part (i : ℕ) : suffix i=batch i++suffix (i+1) := by
  unfold suffix
  change _=((table.drop (i*20)).take 20).flatMap group++_
  rw [←List.flatMap_append, Nat.add_mul,Nat.one_mul,←List.drop_drop,List.take_append_drop]

theorem rows : raw=table.flatMap group := by
  have start : table.flatMap group=suffix 0 := by rw [suffix,Nat.zero_mul,List.drop_zero]
  have done : suffix 28=[] := by
    rw [suffix,List.drop_eq_nil_of_le (by rw [table_length];decide)]
    rfl
  rw [start,split_part 0,split_part 1,split_part 2,split_part 3,split_part 4,split_part 5,split_part 6,split_part 7,split_part 8,split_part 9,split_part 10,split_part 11,split_part 12,split_part 13,split_part 14,split_part 15,split_part 16,split_part 17,split_part 18,split_part 19,split_part 20,split_part 21,split_part 22,split_part 23,split_part 24,split_part 25,split_part 26,split_part 27,done,List.append_nil]
  unfold raw
  simp only [List.append_assoc]

abbrev Fields := ℕ × ℕ × String × String × ℕ × ℕ × ℕ × ℤ
def fields (r : Raw) : Fields :=
  (r.a,r.s,if r.book.startsWith "gate" then "D" else "I",
    r.book,r.idx,r.g.p+r.i,r.g.q+r.j,r.b)
structure Pack where
  z : ℕ
  n : ℕ
  i : ℕ
  j : ℕ
  b : ℤ
  deriving DecidableEq
def pack (f : Fields) : Option Pack :=
  let (a,_,_,book,idx,p,q,b) := f
  let z := keys.idxOf (book,idx)
  table[z]?.map fun e =>
    let g := e.1.val
    ⟨z,(a-g.x)/g.m,p-g.p,q-g.q,b⟩
def expand (v : Pack) : Option Fields := table[v.z]?.map fun e =>
  let g := e.1.val
  (g.x+g.m*v.n,g.m*2^v.i*3^v.j,if e.2.1.startsWith "gate" then "D" else "I",
    e.2.1,e.2.2.1,g.p+v.i,g.q+v.j,v.b)
def coord (z : ℕ) (r : Raw) : Pack := ⟨z,r.n,r.i,r.j,r.b⟩

theorem row_identity {z : ℕ} (hz : z<table.length) {r : Raw}
    (hr : r∈group table[z]) :
    pack (fields r)=some (coord z r) ∧ expand (coord z r)=some (fields r) := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  have get := List.getElem?_eq_getElem hz
  have idx := find hz
  let e := table[z]
  let a : Raw := ⟨e.1,e.2.1,e.2.2.1,k⟩
  have pm : 0 < e.1.val.m := by
    rw [(gate_ok _ e.1.property).2.1];positivity
  change keys.idxOf (e.2.1,e.2.2.1)=z at idx
  constructor
  · change pack (fields a)=some (coord z a)
    unfold pack fields
    dsimp only
    change (table[keys.idxOf (e.2.1,e.2.2.1)]?).map _=_
    rw [idx,get]
    change some (Pack.mk z ((e.1.val.x+e.1.val.m*a.n-e.1.val.x)/e.1.val.m)
      (e.1.val.p+a.i-e.1.val.p) (e.1.val.q+a.j-e.1.val.q) a.b)=_
    rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ pm,Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left]
    rfl
  · change expand (coord z a)=some (fields a)
    unfold expand coord
    dsimp only
    rw [get]
    rfl


def packed := table.zipIdx.flatMap fun p => (group p.1).map (coord p.2)
def frozen := wallet.map Receipt.tuple

theorem frozen_eq :
    frozen=table.zipIdx.flatMap (fun p => (group p.1).map fields) := by
  change raw.attach.map (fun r => fields r.val)=_
  rw [List.attach_map_val,rows,List.map_flatMap]
  exact (List.zipIdx_map_fst 0 table ▸ (List.flatMap_map Prod.fst
    (fun e => (group e).map fields) (table.zipIdx))).symm

theorem grouped {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x∈xs, f x=g x) : xs.flatMap f=xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem from_fields : frozen.map pack=packed.map some := by
  rw [frozen_eq,packed,List.map_flatMap,List.map_flatMap]
  apply grouped
  rintro ⟨e,z⟩ hz
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hz)
  rw [List.map_map,List.map_map,List.map_inj_left]
  exact fun _ hr => (row_identity h hr).1

theorem to_fields : packed.map expand=frozen.map some := by
  rw [frozen_eq,packed,List.map_flatMap,List.map_flatMap]
  apply grouped
  rintro ⟨e,z⟩ hz
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hz)
  rw [List.map_map,List.map_map,List.map_inj_left]
  exact fun _ hr => (row_identity h hr).2

theorem roundtrip :
    frozen.map (fun x => (pack x).bind expand)=frozen.map some := by
  rw [←to_fields]
  exact (show frozen.map (fun x => (pack x).bind expand)=
      (frozen.map pack).map (fun y => y.bind expand) by rw [List.map_map];rfl).trans
    (by rw [from_fields,List.map_map];rfl)

theorem packed_length : packed.length=53357 := by
  have h := congrArg List.length from_fields
  rw [List.length_map,List.length_map] at h
  rw [←h,frozen,List.length_map,wallet_length]

#print axioms roundtrip
#print axioms packed_length


def active := (table.zipIdx.filter fun p => !(group p.1).isEmpty).map Prod.snd
theorem active_count : active.length=537 := by decide +kernel
theorem active_distinct : active.Nodup := by
  apply (List.filter_sublist (p:=fun p : Entry × ℕ => !(group p.1).isEmpty)
    (l:=table.zipIdx)).map Prod.snd |>.nodup
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

theorem active_iff (z : ℕ) : z∈active ↔ ∃ v∈packed, v.z=z := by
  constructor
  · intro hz
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hp,ne⟩ := List.mem_filter.mp h
    have ex : ∃ r, r∈group p.1 := by
      cases e : group p.1 with
      | nil => simp [e] at ne
      | cons x xs => exact ⟨x, List.mem_cons_self⟩
    obtain ⟨r,hr⟩ := ex
    exact ⟨coord p.2 r,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨r,hr,rfl⟩⟩,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    refine List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,?_⟩,rfl⟩
    cases e : group p.1 with
    | nil => simp [e] at hr
    | cons => rfl

def bounds (r : Raw) := decide (13≤r.i ∧ r.i≤40 ∧ r.j≤12 ∧ 7686≤r.n ∧ r.n≤634621874477347)
theorem bounds0 : (batch 0).all bounds=true := by decide +kernel
theorem bounds1 : (batch 1).all bounds=true := by decide +kernel
theorem bounds2 : (batch 2).all bounds=true := by decide +kernel
theorem bounds3 : (batch 3).all bounds=true := by decide +kernel
theorem bounds4 : (batch 4).all bounds=true := by decide +kernel
theorem bounds5 : (batch 5).all bounds=true := by decide +kernel
theorem bounds6 : (batch 6).all bounds=true := by decide +kernel
theorem bounds7 : (batch 7).all bounds=true := by decide +kernel
theorem bounds8 : (batch 8).all bounds=true := by decide +kernel
theorem bounds9 : (batch 9).all bounds=true := by decide +kernel
theorem bounds10 : (batch 10).all bounds=true := by decide +kernel
theorem bounds11 : (batch 11).all bounds=true := by decide +kernel
theorem bounds12 : (batch 12).all bounds=true := by decide +kernel
theorem bounds13 : (batch 13).all bounds=true := by decide +kernel
theorem bounds14 : (batch 14).all bounds=true := by decide +kernel
theorem bounds15 : (batch 15).all bounds=true := by decide +kernel
theorem bounds16 : (batch 16).all bounds=true := by decide +kernel
theorem bounds17 : (batch 17).all bounds=true := by decide +kernel
theorem bounds18 : (batch 18).all bounds=true := by decide +kernel
theorem bounds19 : (batch 19).all bounds=true := by decide +kernel
theorem bounds20 : (batch 20).all bounds=true := by decide +kernel
theorem bounds21 : (batch 21).all bounds=true := by decide +kernel
theorem bounds22 : (batch 22).all bounds=true := by decide +kernel
theorem bounds23 : (batch 23).all bounds=true := by decide +kernel
theorem bounds24 : (batch 24).all bounds=true := by decide +kernel
theorem bounds25 : (batch 25).all bounds=true := by decide +kernel
theorem bounds26 : (batch 26).all bounds=true := by decide +kernel
theorem bounds27 : (batch 27).all bounds=true := by decide +kernel

theorem ranges : raw.all bounds=true := by
  simp only [raw,List.all_append,bounds0,bounds1,bounds2,bounds3,bounds4,bounds5,bounds6,bounds7,bounds8,bounds9,bounds10,bounds11,bounds12,bounds13,bounds14,bounds15,bounds16,bounds17,bounds18,bounds19,bounds20,bounds21,bounds22,bounds23,bounds24,bounds25,bounds26,bounds27, Bool.and_self]

theorem packed_bounds : ∀ v∈packed, v.z<545 ∧ 13≤v.i ∧ v.i≤40 ∧ v.j≤12 ∧
    -2≤v.b ∧ v.b≤2 := by
  intro v hv
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hv
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  have h : r∈raw := by
    rw [rows]
    exact List.mem_flatMap.mpr ⟨p.1,List.fst_mem_of_mem_zipIdx hp,hr⟩
  have lim := List.snd_lt_of_mem_zipIdx hp
  rw [table_length,Nat.add_zero] at lim
  obtain ⟨lo,hi,j,_⟩ := of_decide_eq_true (List.all_eq_true.mp ranges r h)
  refine ⟨lim,lo,hi,j,?_⟩
  change -2≤r.b ∧ r.b≤2
  change -2≤(↑(r.k%5) : ℤ)-2 ∧ (↑(r.k%5) : ℤ)-2≤2
  have hx : r.k%5<5 := Nat.mod_lt _ (by decide)
  omega

#print axioms active_count
#print axioms active_iff
#print axioms packed_bounds

theorem both_directions :
    packed.map (fun x => (expand x).bind pack)=packed.map some := by
  rw [←from_fields]
  exact (show packed.map (fun x => (expand x).bind pack)=
      (packed.map expand).map (fun y => y.bind pack) by rw [List.map_map];rfl).trans
    (by rw [to_fields,List.map_map];rfl)

theorem reversible {v : Pack} (hv : v ∈ packed) :
    ∃ f, expand v = some f ∧ pack f=some v := by
  have h : (expand v).bind pack=some v := List.map_inj_left.mp both_directions v hv
  cases e : expand v with
  | none => simp [e] at h
  | some f => exact ⟨f,rfl,by simpa [e] using h⟩

#print axioms reversible


/-- The original seven-column gate file uses its printed base c, whereas
the Interior license uses c mod m. Direct licenses keep the printed base.
The two-bit shifts below reconstruct every c, in frozen gate order. -/
def shifts : ℕ := 0x5556aa9aaaaaaaaaaaaaaaaa55aaaaaaaaaaaa55555aaaaaaaaaaaaaaaa9aaaaaaaaa9aaaaaaaaaaaaaaaaaaaaaaaaa6aaaaaaaaaaaaaaaaaaaaaaaa95aaaaaaaaaa9aaaaaaaaaaaaaaaaaaaaaaaaa56a6aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa95555aaaaaaaaaaaaaaaaa955555556aaaaaaaaaaaaaaaaaaa955aaaaaaaaaaaaa
def delta (z : ℕ) := (shifts >>> (2*z)) % 4
def origin (e : Entry) (z : ℕ) := e.1.val.x + e.1.val.m*delta z
def printedBases : List ℕ := [699159234610,6913073458,21848725810,995482570546,9438649558066,169895691998002,15927721124914,4719324777778,28315948667698,322536352799026,382265307021106,6719507350066,84947846005810,32773088818,47783163635506,56631897642034,18877299213106,2654620201522,2097477688114,1327310099506,43697451826,21152772658,601678870066,64981317973042,61681485420082,50139905842,19576613170,1057137117490,528568558642,3010363119154,39153226546,862981613362,2184422208562,26213066502706,33175912292146,431490806578,13628371930930,23660367922,897341361202,1967478423346,4084369924932658,268929706991410,1912389027471154,1434291770603314,119524314216754,1660059919666,983739211570,11804870538802,491869605682,163956535858,13663044658,71887073842,1022393940274,4089575761714,24537454645042,908794612018,56485589554,200837652274,401675307058,2142268305202,10845233289010,267783537970,28920622090546,11157647410,28728585010,3677258870578,817168637746,831932722,10222789374514,7667092030258,378621828658,284464880434,455657734450,23041655313202,33752424754,1280091958066,47410813234,21977788354354,1831482362674,43955576704306,93877779543346,2670301284788530,915741181234,6181252973362,457870590514,120591431218,571723570,299600925490,8521981880626,25565945637682,38348918456626,17043963763762,3195743205682,97070699874610,12782972823346,1420330314034,5681321358130,690280544636722,345140272318258,230093514878770,315628964146,34422054706,5576372863282,4956775879474,66916474391602,21172790725426,19827103523122,10586395362610,112921550534962,59481310569778,1652258621746,9913551729202,4956775861042,401498844760882,602248267141426,535331793014578,59481310334770,183584291122,33980074463026,559342789426,90613531887922,372895192882,1241437270834,33518806313266,67037612626738,33518806308658,8379701577010,3724311808306,1862155904050,10605559797298,22989579058,2633006674738,189576480584242,71091180214066,17772795053362,833099767858,15355694921167666,3838923730291762,189576480508210,7021351129906,3047461426,2980899025714,214624729854514,80484273690418,20121068422450,8942697072946,4471348536370,965811283856434,76397181633586,883229340466,1620665650,2489342584114,103722607666,700127605810,3241331506,738154883890,1107232325938,105154264882,102209945462578,1197772798258,88723910962,252655199794,689917132246834,1164235160666674,204419891035954,798515200306,841234120498,158860161586,2259344521522,9037378086706,334717707826,81336403030834,40668201515314,18074756228914,6588248645440306,4518689057074,669435415858,564836135986,9037378178866,1004153130802,366013816256818,669435420466,323264470834,646528939570,41942381130802,471319597013554,2013234294274354,4241876373121330,157106532340018,969793406002,17456281306930,176744848232242,6546105489970,706979392915762,4364070326578,1227394777906,49709488508722,530234544093490,149128465526578,335539047435058,2182035160882,210827287090,204924123057970,1383237830642482,2459089476697906,900545462578,45538694009650,66707071282,93701016370,463603762,75839007538,2157198439474,719066147122,146176586290,519738974002,153996733234,2417379634,2406085643160370,14852380513330,12531696058162,183362722354,109646660800306,21658599663922,10829299834162,986819947388722,1665258661218610,2631519859700530,3045740578354,802170358066,452624785714,29727629362,346743068914738,25684671771442,713463104818,356731552306,267548663602,4280778606898,25684671640114,33443582770,951284132146,634189418290,51369342897970,57790510760242,38527007173426,1902568255282,237821031730,158547354418,1040229192448306,1902568252978,16721791282,8508521935666,612613579371058,229730092259122,57432523064626,918920368991026,102102263221042,327096166500658,13956103104028210,16540566641809714,1550678122669618,5513522213928754,8270283320893234,1744512888001330,2127130483762,840347845426,420173922610,44913938482,874707590962,5604449711410,3228163033773106,159415458457906,984046039858,1312061386546,2952138119986,591094305586,2624122761778,4203337266226,5904276214834,4981733056306,1968092070706,538027169831218,4981733054002,70851314545714,2624122759474,3936184139314,1434739118782258,37830035358514,23063578930,147626716978,105097535794,98417811250,1038872171314,29550141761842,88650425281330,132975637922098,59100283526194,364816564786,91204141618,416356173874,832712347954,641741992498,450715912498,901431825202,67806581554,175754663202610,131815997424946,43938665807410,977517314866,375366648913714,723270219058,98861998085938,74146498564402,21354191586579250,148292997129010,263631994896178,2169810657586,1502115634,769083208498,10382623314994,384541604146,1231922594098,144203102002,10382623344946,39421523012914,140165415157042,6921748896562,5191311672370,3151636763698,87545465650,175090931506,542613509938,52090896941362,296673936486706,18987131935150642,1582260994595890,3164521989191986,43951694293810,2002549071262258,6329043978310450,321548746546,746176709170,11506862386,658577626930,439051751218,208378077490,390268223794,629058417202,8946608601394,35786434406194,110451958066,5561070130,3203176398130,2335115594289970,4804764597298,19219058389810,518914576525618,4054020129586,164187815251762,1751336696019250,492563445755698,1108267752950578,7207146897202,687568656178,458379104050,217551020338,22002197024818,74257414960690,326326530610,445544489926450,66006591100210,814896186418,24752471689522,12376235844658,2673266942446642,211459592127538,1833516421426,2444688561970,2260648359730,2543229404722,2197350205682482,309002372674354,732450068561458,412003163565874,81383340943666,4394700410964274,162766681887538,1130324179762,167455434034,119735538978610,739108265266,319294770596146,875980166194,7781610034,495880876594,7052528023858,28210112096050,696545977906,126945504511282,3526264014130,146927667250,107110269466930,6268913805106,174136494898,123388408663858,12186509497138,329035756423474,2570591846962,2220991355731762,14991691651183666,416435879199538,658071512810290,451352203570,41255262514,626365372978,2227076881714,2675509903666,135294920561458,198185918770,180393227352370,14611851415544626,2739722140415026,770546851992370,16911865064242,28538772295474,270589841024050,4870617138385714,456620356723762,171232633771570,27739686670995250,270589841021746,15032768944690,371179480114,405539218738,217170275122,343182656818,1209420082,16719023259442,619223083570,1857669248818,2786503873330,77402884402,687942549298,846298324866610,62688764804914,1031913824050,290225762866,1881969202,1277989426,66665465650,899983786546,126560219698,1799967568690,899983784242,7688533344562,48599124350770,84373479730,438460563250,11838435206194,67423588010290,328845422386,26636479220530,1917826503819058,1078777408398130,119864156488498,319637750634802,17757652812850,8427948502834,1917826503754546,2666655580978,493268133682,219230281522,3329559843634,1664779921714,351164514610,2630763332146,739902186802,53272957450546,175582257202,6659119680562,369951093298,57001789234,108214334002,72142889266,2183959090,1360415026,18806377365298,13709849099424562,95207285412658,2089597482802,3134396224306,87066560818,42314348565298,18806377139506,126943045691698,53554097401138,63471522845746,10578587141170,4701594288178,18806377153330,1662404914,7660361871154,77561163945010,39897718066,359079461938,113614986034,51707442541618,34471628361010,2553453950770,3830180926258,3231715119922,17235813973042,349025232964402,6463430240050,718158914866,51707441871154,170422476850,6463430233138,359079457330,1579979314,816791565106,167467795586866,83733897793330,334935591173938,38287104562,129218978098,76329142066,144906105394,2060886831922,1030443415858,8803045900594,55643944458034,96604070194,31129325362,102956847922,64302142258,132185465650,810292663090,14296163122,655673840434,83629495090,501055017778,678889313074,833508135730,524270490418,136054711090]
theorem exact_bases : (table.zipIdx.map (fun p => origin p.1 p.2))=printedBases := by
  decide +kernel
def printPack (v : Pack) : Pack := {v with n := v.n-delta v.z}
def restore (v : Pack) : Pack := {v with n := delta v.z+v.n}
def encoded := packed.map printPack
def decode (v : Pack) := expand (restore v)
def encode (f : Fields) := (pack f).map printPack

theorem printed_formula (v : Pack) :
    decode v=table[v.z]?.map (fun e =>
      let g := e.1.val
      (origin e v.z+g.m*v.n,g.m*2^v.i*3^v.j,
       if e.2.1.startsWith "gate" then "D" else "I",
       e.2.1,e.2.2.1,g.p+v.i,g.q+v.j,v.b)) := by
  unfold decode expand restore origin
  dsimp only
  simp only [Nat.mul_add,Nat.add_assoc]

theorem ordinal {v : Pack} (h : v∈packed) : 7686≤v.n ∧ v.n≤634621874477347 := by
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  have hr' : r∈raw := by
    rw [rows]
    exact List.mem_flatMap.mpr ⟨p.1,List.fst_mem_of_mem_zipIdx hp,hr⟩
  have hb := of_decide_eq_true (List.all_eq_true.mp ranges r hr')
  exact hb.2.2.2

theorem restores {v : Pack} (h : v∈packed) : restore (printPack v)=v := by
  have l := (ordinal h).1
  have t : delta v.z<4 := Nat.mod_lt _ (by decide)
  have e : delta v.z+(v.n-delta v.z)=v.n := Nat.add_sub_of_le (by omega)
  simp only [restore,printPack,e]

theorem encoded_bounds {v : Pack} (h : v∈encoded) :
    v.z<545 ∧ v.n<2^50 ∧ 13≤v.i ∧ v.i≤40 ∧ v.j≤12 ∧ -2≤v.b ∧ v.b≤2 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  obtain ⟨h1,h2⟩ := packed_bounds x hx
  exact ⟨h1,(Nat.sub_le x.n _).trans_lt ((ordinal hx).2.trans_lt (by decide)),h2⟩

theorem printed_encoding : frozen.map encode=encoded.map some := by
  have eq := congrArg (List.map (fun m : Option Pack => m.map printPack)) from_fields
  rw [List.map_map,List.map_map] at eq
  rw [encoded,List.map_map]
  exact eq

theorem printed_decoding : encoded.map decode=frozen.map some := by
  rw [←to_fields,encoded,List.map_map,List.map_inj_left]
  intro v hv
  change expand (restore (printPack v))=_
  rw [restores hv]

theorem printed_roundtrip :
    frozen.map (fun f => (encode f).bind decode)=frozen.map some := by
  rw [←printed_decoding]
  exact (show frozen.map (fun x => (encode x).bind decode)=
      (frozen.map encode).map (fun y => y.bind decode) by rw [List.map_map];rfl).trans
    (by rw [printed_encoding,List.map_map];rfl)
theorem encoded_count : encoded.length=53357 := by rw [encoded,List.length_map,packed_length]
theorem printed_use (z : ℕ) : z∈active ↔ ∃ v∈encoded, v.z=z := by
  rw [active_iff]
  constructor
  · rintro ⟨v,h,rfl⟩
    exact ⟨printPack v,List.mem_map_of_mem h,rfl⟩
  · rintro ⟨v,h,rfl⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨x,hx,rfl⟩

#print axioms printed_roundtrip
#print axioms encoded_bounds


/-- Nine bytes, little endian, with field widths 10/50/5/4/3.
The last three fields are i-13, j, b+2. -/
def number (v : Pack) :=
  v.z+1024*(v.n+1125899906842624*((v.i-13)+32*(v.j+16*(v.b+2).toNat)))
def unnumber (x : ℕ) : Pack :=
  let a := x/1024
  let c := a/1125899906842624
  let d := c/32
  ⟨x%1024,a%1125899906842624,13+c%32,d%16,(↑(d/16) : ℤ)-2⟩

theorem nine_bytes {v : Pack} (h : v∈encoded) :
    number v<2^72 ∧ unnumber (number v)=v := by
  obtain ⟨hz,hn,hil,hih,hj,hbl,hbh⟩ := encoded_bounds h
  cases v with
  | mk z n i j b =>
    change z<545 at hz
    change n<1125899906842624 at hn
    change 13≤ i at hil
    change i≤40 at hih
    change j≤12 at hj
    change -2≤ b at hbl
    change b≤2 at hbh
    dsimp only [number,unnumber]
    constructor
    · omega
    · rw [Pack.mk.injEq]
      exact ⟨by omega,by omega,by omega,by omega,by omega⟩

def wire := encoded.map number
theorem wire_length : wire.length=53357 := by rw [wire,List.length_map,encoded_count]

theorem wire_decode : wire.map (fun x => decode (unnumber x))=frozen.map some := by
  rw [←printed_decoding,wire,List.map_map,List.map_inj_left]
  intro v hv
  change decode (unnumber (number v))=_
  rw [(nine_bytes hv).2]

#print axioms nine_bytes
#print axioms wire_decode

end
end CollatzConjecture.K24Roundtrip
