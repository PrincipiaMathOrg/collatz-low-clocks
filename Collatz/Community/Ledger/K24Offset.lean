import Collatz.Community.Ledger.K24Round
namespace CollatzConjecture.K24Offset
open K24Tickets K24Arm K24Roundtrip
open NativeUpperPathAPI (Form Q value upper)
open Row314TwoFamilyIndependentFootprints (Shield)
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
set_option Elab.async false

structure Item where
  id : ℕ
  z : ℕ
  orig : ℕ
  used : ℕ
  a : ℕ
  s : ℕ
  P : ℕ
  Q : ℕ

def Item.form (v : Item) : Form := ⟨v.a,v.s,v.P⟩
def row (e : Entry) (k : ℕ) : Raw := ⟨e.1,e.2.1,e.2.2.1,k⟩
def test (v : Item) := match table[v.z]? with
  | none => false
  | some e =>
    let r := row e v.used
    decide (v.orig ∈ bits 845 e.2.2.2 0 ∧ v.orig/5=v.used/5 ∧ r.a=v.a ∧
      r.s=v.s ∧ r.g.p+r.i=v.P ∧ r.g.q+r.j=v.Q ∧ r.valid=true ∧
      (row e v.orig).n+v.used%5=r.n+v.orig%5)

def book : List Item := [
  ⟨54,0,383,383,13475347649800825948210,14360384937416422588416,53,13⟩,
  ⟨261,1,94,94,770195916141175090,820781032088272896,50,6⟩,
  ⟨387,1,334,334,665449266656284844338,709154811724267782144,55,9⟩,
  ⟨398,1,363,363,49292538270895120690,52529986053649465344,56,6⟩,
  ⟨3613,20,813,813,7098125510970329674546,7564317991725523009536,60,8⟩,
  ⟨7915,50,499,499,1996347799965402235954,2127464435172803346432,55,10⟩,
  ⟨8957,55,808,808,2366041836995280455986,2521439330575174336512,60,7⟩,
  ⟨9160,56,543,543,788680612329120707122,840479776858391445504,60,6⟩,
  ⟨10473,64,369,369,2994521699945465735986,3191196652759205019648,54,11⟩,
  ⟨10815,66,443,443,8983565099909042134834,9573589958277615058944,54,12⟩,
  ⟨13005,86,19,19,64182992894152498,68398419340689408,48,5⟩,
  ⟨15836,117,747,747,3549062755472954226994,3782158995862761504768,59,8⟩,
  ⟨18506,150,38,38,5198822395742872882,5540271966595842048,48,9⟩,
  ⟨18624,150,403,403,1369237174185714994,1459166279268040704,54,4⟩,
  ⟨18633,150,418,418,36969403703155582258,39397489540237099008,54,7⟩,
  ⟨18775,150,803,803,788680612328613963058,840479776858391445504,60,6⟩,
  ⟨18847,151,578,578,7985391199861052892466,8509857740691213385728,57,10⟩,
  ⟨19135,153,238,238,2245891274960921130034,2393397489569403764736,52,12⟩,
  ⟨19321,154,103,103,10397644791485745970,11080543933191684096,49,9⟩,
  ⟨20101,157,808,808,2366041837003388927794,2521439330575174336512,60,7⟩,
  ⟨23539,205,163,163,11978086799791191310642,12764786611036820078592,56,11⟩,
  ⟨23698,207,318,318,887265688873421578546,945539748965690376192,57,8⟩,
  ⟨23926,208,728,728,43815589596455242546,46693320936577302528,59,4⟩,
  ⟨24054,209,282,282,3080783641905858610,3283124128353091584,52,6⟩,
  ⟨24205,209,658,658,7302598262398257202,7782220156096217088,58,3⟩,
  ⟨26174,229,808,808,2366041837002967097650,2521439330575174336512,60,7⟩,
  ⟨30266,287,614,614,2366041836995889744178,2521439330575174336512,60,7⟩,
  ⟨31170,297,628,628,7985391199859506201138,8509857740691213385728,57,10⟩,
  ⟨35182,349,212,212,513463940315029810,547187354725515264,51,5⟩,
  ⟨35205,349,363,363,166362316664380530994,177288702931066945536,53,9⟩,
  ⟨37619,392,163,163,6931763194307408434,7387029288794456064,50,8⟩,
  ⟨40519,435,789,789,29210393050155993394,31128880624384868352,60,3⟩,
  ⟨41758,446,667,667,65723384359897829938,70039981404865953792,58,5⟩,
  ⟨41806,446,799,799,262893537444817048114,280159925619463815168,60,5⟩,
  ⟨41975,447,489,489,221816422218943205938,236384937241422594048,55,8⟩,
  ⟨45987,483,358,358,55454105554788323890,59096234310355648512,53,8⟩,
  ⟨49267,509,319,319,161704171798148452930354,172324619248997071060992,55,14⟩,
  ⟨50265,517,389,389,17967130199794272547378,19147179916555230117888,55,12⟩,
  ⟨50332,517,563,563,1183020918498959143474,1260719665287587168256,59,7⟩,
  ⟨50607,518,543,543,49292538270695854642,52529986053649465344,56,6⟩,
  ⟨50700,518,727,727,43815589573187899954,46693320936577302528,59,4⟩,
  ⟨51326,524,418,418,887265688880895828274,945539748965690376192,57,8⟩,
  ⟨53007,539,438,438,24646269135442203442,26264993026824732672,55,6⟩,
  ⟨27388,483,45,48,46789401561967399474,49862447699362578432,48,11⟩,
  ⟨31531,154,481,483,73938807406311164722,78794979080474198016,55,7⟩,
  ⟨38801,447,547,548,147877614812249494066,157589958160948396032,56,7⟩,
  ⟨47842,2,55,58,421104614056275810610,448762029294263205888,48,13⟩,
  ⟨66174,525,496,498,1996347799960422598450,2127464435172803346432,55,10⟩,
  ⟨67463,349,312,313,2245891274960729743666,2393397489569403764736,52,12⟩,
  ⟨78443,525,685,688,5323594133242312279858,5673238493794142257152,58,9⟩,
  ⟨78459,208,686,689,5323594133259684154162,5673238493794142257152,58,9⟩,
  ⟨85216,526,155,158,10106510737327202218546,10770288703062316941312,51,14⟩]

def additions := (book.filter fun v => v.orig != v.used).map Item.id
theorem nine : additions=[27388,31531,38801,47842,66174,67463,78443,78459,85216] := by decide +kernel
theorem licensed : book.all test=true := by decide +kernel

def paths : List (ℕ × List ℕ) := [
  (5002414080,[49, 77, 10, 90, 35, 37]),
  (7186704384,[49, 18, 86, 72, 74]),
  (15776638976,[49, 18, 86, 72, 74]),
  (3462162432,[56, 78, 4, 88, 29, 1, 92, 69]),
  (12052097024,[56, 82, 39, 84, 88, 29, 1, 92, 69]),
  (2544166912,[49, 47, 15, 61, 94, 9]),
  (11134101504,[49, 47, 15, 61, 94, 9]),
  (15765006336,[49, 43, 41, 97, 35, 37]),
  (14586406912,[49, 65, 22, 98, 102, 35, 37]),
  (6667560960,[21, 80, 16, 98, 102, 52, 33, 35, 37]),
  (12036270080,[2, 27, 55, 97, 24, 35, 37]),
  (13065402368,[56, 7, 51, 101, 71]),
  (5087115264,[45, 13, 90, 35, 37]),
  (4013373440,[45, 30, 66, 101, 71]),
  (12603308032,[45, 30, 66, 101, 71]),
  (16898275328,[45, 30, 66, 101, 71]),
  (9105258496,[45, 62, 59, 101, 71])]

def forms := (book.map Item.form).toArray
def validPath (p : ℕ × List ℕ) := NativeUpperPathAPI.check forms p.1 34 (upper buyer) buyer p.2
theorem paths_verified : paths.all validPath=true := by decide +kernel
theorem count : (paths.map Prod.fst).length=17 ∧ (paths.map Prod.fst).Nodup := by decide +kernel

/-- The parent row is in the full historical table. The shift is exact even at
the lower boundary of the natural number subtraction in Raw.n. -/
theorem origin {v : Item} (hv : v ∈ book) :
    ∃ e : Entry, table[v.z]?=some e ∧ row e v.orig ∈ raw ∧
      v.orig/5=v.used/5 ∧ (row e v.orig).n+v.used%5=(row e v.used).n+v.orig%5 ∧
      ∃ w : Code, TicketOK w ∧ w.g=e.1.val ∧ w.form=v.form ∧
        w.P=v.P ∧ w.Q=v.Q ∧ w.a=(row e v.used).a ∧ w.s=(row e v.used).s := by
  have h := List.all_eq_true.mp licensed v hv
  unfold test at h
  cases eq : table[v.z]? with
  | none => simp [eq] at h
  | some e =>
    rw [eq] at h
    obtain ⟨bit,keep,ha,hs,hp,hq,price,offset⟩ := of_decide_eq_true h
    refine ⟨e,rfl,?_,keep,offset,?_⟩
    · rw [rows]
      exact List.mem_flatMap.mpr ⟨e,List.mem_of_getElem? eq,List.mem_map.mpr ⟨_,bit,rfl⟩⟩
    · let r := row e v.used
      have legal : r.a<cap*A ∧ r.s≤cap*M := of_decide_eq_true price
      obtain ⟨w,hg,wa,ws,wp,wq⟩ := encode r.lic.property r.n r.i r.j legal.1 legal.2
      refine ⟨w,ticket w,hg,?_,wp.trans hp,wq.trans hq,wa,ws⟩
      unfold Code.form Item.form
      rw [wa.trans ha,ws.trans hs,wp.trans hp]

theorem affordable_book {old : ℕ → ℕ} {K : ℕ} (pk : 0<K)
    (fee : Fee old K) (p1 : P1 old K) {P : ℕ → Prop} {u : ℕ}
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) :
    NativeUpperPathAPI.Wallet forms P u := by
  intro i
  change 0 < forms[i.val].a ∧ Q P (value forms[i.val] u)
  have mem : forms[i.val] ∈ book.map Item.form := by
    simpa only [forms,List.mem_toArray] using Array.getElem_mem (xs:=forms) i.isLt
  obtain ⟨v,hv,eq⟩:=List.mem_map.mp mem
  obtain ⟨_,_,_,_,_,w,hw,_,form,_⟩ := origin hv
  rw [←eq,←form]
  exact ⟨hw.1,affordable pk gates_valid fee p1 [w] sh below w (by simp)⟩

theorem repaired {old : ℕ → ℕ} {K : ℕ} (pk : 0<K)
    (fee : Fee old K) (p1 : P1 old K) {P : ℕ → Prop} (inv : Inv P) {u : ℕ}
    (addr : u%2^34 ∈ paths.map Prod.fst)
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) : Q P (B u) := by
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp addr
  have e : p.1+2^34*(u/2^34)=u := by rw [eq,Nat.mod_add_div]
  have bud : NativeUpperPathAPI.Wallet forms P (p.1+2^34*(u/2^34)) := by
    rw [e]
    exact affordable_book pk fee p1 sh below
  have ok := List.all_eq_true.mp paths_verified p hp
  have v := NativeUpperPathAPI.chain (f:=buyer) (g:=upper buyer) (path:=p.2)
      (r:=p.1) (h:=34) inv ok _ bud
  rw [e,NativeUpperPathAPI.upper_value (by decide : 0<buyer.a)] at v
  exact v

open Row314CriticalOriginal (old)
open Row314CostedPointed (K)
theorem repaired_old {P : ℕ → Prop} (inv : Inv P) {u : ℕ}
    (addr : u%2^34 ∈ paths.map Prod.fst)
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) : Q P (B u) :=
  repaired (Nat.succ_pos _) old_fee old_shield inv addr sh below

#print axioms repaired_old
#print axioms origin
#print axioms repaired
end
end CollatzConjecture.K24Offset
