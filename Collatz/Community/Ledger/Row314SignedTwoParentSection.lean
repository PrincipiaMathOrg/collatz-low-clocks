import Collatz.Community.Ledger.Row314SignedThreeGuards

namespace CollatzConjecture.Row314SignedTwoParentSection
open ThreeHeightSixGateCertificates (Form value)
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound pull pull_sound)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Active Inv)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 120000000
set_option maxRecDepth 90000

abbrev roots := Row314SignedThreeOrigins.buyers
def atLine (r : Ray) (j : ℕ) := r.1+r.2*j
private structure Entry where
  root : Ray
  src : Form
  dst : Form
  reg : Ray
  deriving DecidableEq
private structure Cert where
  e : Entry
  licence : Form
  index : Ray
  deriving DecidableEq
private def entries : List Entry := [
  ⟨(3961234,18874368),⟨5240242,3359232⟩,⟨3820136338,2448880128⟩,(3533,4096)⟩,
  ⟨(3961234,18874368),⟨1152946,1119744⟩,⟨1120663954,1088391168⟩,(511,1024)⟩,
  ⟨(3961234,18874368),⟨13078450,10077696⟩,⟨9534189970,7346640384⟩,(1632,4096)⟩,
  ⟨(3961234,18874368),⟨13184434,10077696⟩,⟨21625767442,16529940864⟩,(8541,16384)⟩,
  ⟨(3961234,18874368),⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,(432,512)⟩,
  ⟨(3961234,18874368),⟨2056114,1119744⟩,⟨15176431954,8264970432⟩,(5003,32768)⟩,
  ⟨(3961234,18874368),⟨34187698,30233088⟩,⟨6230707858,5509980288⟩,(6982,16384)⟩,
  ⟨(3961234,18874368),⟨150115762,90699264⟩,⟨492454744210,297538935552⟩,(3699,8192)⟩,
  ⟨(9527698,18874368),⟨5240242,3359232⟩,⟨3820136338,2448880128⟩,(1541,4096)⟩,
  ⟨(9527698,18874368),⟨1152946,1119744⟩,⟨1120663954,1088391168⟩,(125,1024)⟩,
  ⟨(9527698,18874368),⟨13078450,10077696⟩,⟨9534189970,7346640384⟩,(968,4096)⟩,
  ⟨(9527698,18874368),⟨13184434,10077696⟩,⟨21625767442,16529940864⟩,(4605,16384)⟩,
  ⟨(9527698,18874368),⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,(77,512)⟩,
  ⟨(9527698,18874368),⟨2056114,1119744⟩,⟨15176431954,8264970432⟩,(29899,32768)⟩,
  ⟨(9527698,18874368),⟨34187698,30233088⟩,⟨6230707858,5509980288⟩,(11558,16384)⟩,
  ⟨(9527698,18874368),⟨150115762,90699264⟩,⟨492454744210,297538935552⟩,(6211,8192)⟩,
  ⟨(9527698,18874368),⟨286747570,272097792⟩,⟨27527766418,26121388032⟩,(76,128)⟩]
private def certs : List Cert := [
  ⟨⟨(3961234,18874368),⟨5240242,3359232⟩,⟨3820136338,2448880128⟩,(3533,4096)⟩,⟨3983921074,2415919104⟩,(14,128)⟩,
  ⟨⟨(3961234,18874368),⟨13078450,10077696⟩,⟨9534189970,7346640384⟩,(1632,4096)⟩,⟨3983921074,2415919104⟩,(33,128)⟩,
  ⟨⟨(3961234,18874368),⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,(432,512)⟩,⟨11813051314,9663676416⟩,(701,4096)⟩,
  ⟨⟨(3961234,18874368),⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,(432,512)⟩,⟨494206507954,309237645312⟩,(89550,131072)⟩,
  ⟨⟨(3961234,18874368),⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,(432,512)⟩,⟨2100033018802,1391569403904⟩,(13260,65536)⟩,
  ⟨⟨(3961234,18874368),⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,(432,512)⟩,⟨579893779378,309237645312⟩,(120141,131072)⟩,
  ⟨⟨(3961234,18874368),⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,(432,512)⟩,⟨187736316850,154618822656⟩,(60483,65536)⟩,
  ⟨⟨(3961234,18874368),⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,(432,512)⟩,⟨490648689586,347892350976⟩,(14954,16384)⟩,
  ⟨⟨(3961234,18874368),⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,(432,512)⟩,⟨824087993266,463856467968⟩,(7484,65536)⟩,
  ⟨⟨(3961234,18874368),⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,(432,512)⟩,⟨308843699122,154618822656⟩,(3655,65536)⟩,
  ⟨⟨(3961234,18874368),⟨150115762,90699264⟩,⟨492454744210,297538935552⟩,(3699,8192)⟩,⟨599548106674,309237645312⟩,(4005,8192)⟩,
  ⟨⟨(9527698,18874368),⟨286747570,272097792⟩,⟨27527766418,26121388032⟩,(76,128)⟩,⟨40106558386,38654705664⟩,(55691,65536)⟩,
  ⟨⟨(9527698,18874368),⟨286747570,272097792⟩,⟨27527766418,26121388032⟩,(76,128)⟩,⟨160138162,150994944⟩,(173,256)⟩,
  ⟨⟨(9527698,18874368),⟨286747570,272097792⟩,⟨27527766418,26121388032⟩,(76,128)⟩,⟨22828843954,9663676416⟩,(7526,16384)⟩,
  ⟨⟨(9527698,18874368),⟨286747570,272097792⟩,⟨27527766418,26121388032⟩,(76,128)⟩,⟨604275634,301989888⟩,(438,512)⟩,
  ⟨⟨(9527698,18874368),⟨286747570,272097792⟩,⟨27527766418,26121388032⟩,(76,128)⟩,⟨5892637618,4831838208⟩,(4684,8192)⟩]
def bands (r : Ray) : List Ray := if r=(3961234,18874368) then [
  (149084295688594,1283918464548864),
  (1005029938721170,3851755393646592),
  (1710708054090871186,9983749980331966464),
  (218274722214861107602,319479999370622926848),
  (32322503953258148242,159739999685311463424),
  (292838417441505440146,319479999370622926848),
  (147425683963320758674,159739999685311463424),
  (36451525551569269138,39934999921327865856),
  (18243856520055648658,159739999685311463424),
  (8910902742054891922,159739999685311463424),
  (9763044123945496978,19967499960663932928)] else [
  (186206969027191186,219122084616339456),
  (580444769837458,855945643032576),
  (25165477243347346,54780521154084864),
  (1466482251882898,1711891286065152),
  (15663143190618514,27390260577042432)]
def pending : List Ray := [
  (149084295688594,1283918464548864),
  (1005029938721170,3851755393646592),
  (1710708054090871186,9983749980331966464),
  (292838417441505440146,319479999370622926848),
  (147425683963320758674,159739999685311463424),
  (8910902742054891922,159739999685311463424),
  (9763044123945496978,19967499960663932928),
  (25165477243347346,54780521154084864),
  (1466482251882898,1711891286065152),
  (15663143190618514,27390260577042432)]
def signed : List Ray := [
  (22835602,75497472),
  (287076754,603979776),
  (589066642,1207959552),
  (47276434,75497472),
  (160522642,301989888)]
private def par (e : Entry) : Ray := (value e.src e.reg.1,e.src.slope*e.reg.2)
private def land (z : Cert) : Ray :=
  (value z.e.dst (atLine z.e.reg z.index.1),z.e.dst.slope*z.e.reg.2*z.index.2)
private def protects (f : Form) := entries.all fun e =>
  disjoint f.constant f.slope (par e) || certs.any (fun z => decide (z.e=e ∧ z.licence=f))
private theorem permit {e : Entry} (he : e∈entries) {c : ℕ} (on : In (par e) c)
    (f : Form) (ok : protects f=true) (n : ℕ) (eq : c=value f n := by rfl) :
    ∃ z∈certs, z.e=e ∧ ∃ k, c=value z.licence k := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok e he) with away | found
  · rw [eq] at on
    exact (disjoint_sound away n on).elim
  obtain ⟨z,mem,yes⟩ := List.any_eq_true.mp found
  obtain ⟨src,pay⟩ := of_decide_eq_true yes
  exact ⟨z,mem,src,n,by rw [pay];exact eq⟩

private theorem licensed {e : Entry} (he : e∈entries) {c : ℕ} (pay : CheapSix c)
    (on : In (par e) c) : ∃ z∈certs, z.e=e ∧ ∃ k, c=value z.licence k := by
  rcases pay with donor | ⟨_,_,carry⟩ | image
  · obtain ⟨_,rs,reg,a,used,n,hit⟩ := donor
    have ok : rs.all (fun q => protects q.gate.form)=true := by cases reg <;> decide +kernel
    exact permit he on _ (List.all_eq_true.mp ok a used) n hit
  · obtain ⟨f,gs,reg,g,used,n,_,hit⟩ := carry
    have ok : gs.all (fun q => protects q.form)=true := by cases reg <;> decide +kernel
    exact permit he on _ (List.all_eq_true.mp ok g used) n hit
  · cases image with
    | ray0 n _ => exact permit he on ⟨123919282,63700992⟩ (by decide +kernel) n
    | ray1 n _ => exact permit he on ⟨146867122,75497472⟩ (by decide +kernel) n
    | ray2 n _ => exact permit he on ⟨363106738,339738624⟩ (by decide +kernel) n
    | ray3 n _ => exact permit he on ⟨610846642,362797056⟩ (by decide +kernel) n
    | ray4 n _ => exact permit he on ⟨1601921458,1207959552⟩ (by decide +kernel) n
    | ray5 n _ => exact permit he on ⟨2316852658,1811939328⟩ (by decide +kernel) n
    | ray6 n _ => exact permit he on ⟨3604323250,2717908992⟩ (by decide +kernel) n
    | ray7 n _ => exact permit he on ⟨3672876466,2717908992⟩ (by decide +kernel) n
    | ray8 n _ => exact permit he on ⟨4593941938,3623878656⟩ (by decide +kernel) n
    | ray9 n _ => exact permit he on ⟨6107508658,3057647616⟩ (by decide +kernel) n
    | ray10 n _ => exact permit he on ⟨6436764082,4831838208⟩ (by decide +kernel) n
    | ray11 n _ => exact permit he on ⟨7422300082,5804752896⟩ (by decide +kernel) n
    | ray12 n _ => exact permit he on ⟨10042519474,6879707136⟩ (by decide +kernel) n
    | ray13 n _ => exact permit he on ⟨14119604146,9663676416⟩ (by decide +kernel) n


private def clear (f : Form) := roots.all (fun r => disjoint f.constant f.slope r)
private theorem misses {r : Ray} (mem : r∈roots) (f : Form) (ok : clear f=true) (n : ℕ) :
    ¬In r (value f n) := disjoint_sound (r:=r) (a:=f.constant) (d:=f.slope) (List.all_eq_true.mp ok r mem) n
private theorem no_direct {r : Ray} (mem : r∈roots) {c : ℕ} (named : Row314RepriceLower.DirectImages c) : ¬In r c := by
  cases named with
  | ray0 n => exact misses mem ⟨169400530,143327232⟩ (by decide +kernel) n
  | ray1 n => exact misses mem ⟨217176274,143327232⟩ (by decide +kernel) n
  | ray2 n => exact misses mem ⟨301156498,254803968⟩ (by decide +kernel) n
  | ray3 n => exact misses mem ⟨386091154,254803968⟩ (by decide +kernel) n
  | ray4 n => exact misses mem ⟨5086988434,4831838208⟩ (by decide +kernel) n
  | ray5 n => exact misses mem ⟨5144340754,2579890176⟩ (by decide +kernel) n
  | ray6 n => exact misses mem ⟨23149533394,11609505792⟩ (by decide +kernel) n
  | ray7 n => exact misses mem ⟨41154726034,20639121408⟩ (by decide +kernel) n
  | ray8 n => exact misses mem ⟨94931992018,77309411328⟩ (by decide +kernel) n
  | ray9 n => exact misses mem ⟨136744552594,77309411328⟩ (by decide +kernel) n
  | ray10 n => exact misses mem ⟨154156157074,77309411328⟩ (by decide +kernel) n
  | ray11 n => exact misses mem ⟨161728380370,154618822656⟩ (by decide +kernel) n
  | ray12 n => exact misses mem ⟨173067324562,97844723712⟩ (by decide +kernel) n
  | ray13 n => exact misses mem ⟨200822465746,173946175488⟩ (by decide +kernel) n
  | ray14 n => exact misses mem ⟨280554874066,173946175488⟩ (by decide +kernel) n
  | ray15 n => exact misses mem ⟨357017716882,309237645312⟩ (by decide +kernel) n
  | ray16 n => exact misses mem ⟨498764220562,309237645312⟩ (by decide +kernel) n
  | ray17 n => exact misses mem ⟨1112012375698,660451885056⟩ (by decide +kernel) n
  | ray18 n => exact misses mem ⟨1387729143442,1174136684544⟩ (by decide +kernel) n
  | ray19 n => exact misses mem ⟨1451960903314,1391569403904⟩ (by decide +kernel) n
  | ray20 n => exact misses mem ⟨1471344879250,1391569403904⟩ (by decide +kernel) n
  | ray21 n => exact misses mem ⟨1625963701906,1391569403904⟩ (by decide +kernel) n
  | ray22 n => exact misses mem ⟨1761198548626,1391569403904⟩ (by decide +kernel) n
  | ray23 n => exact misses mem ⟨1779108038290,1174136684544⟩ (by decide +kernel) n
  | ray24 n => exact misses mem ⟨1779342873490,1391569403904⟩ (by decide +kernel) n
  | ray25 n => exact misses mem ⟨2089820169874,1391569403904⟩ (by decide +kernel) n
  | ray26 n => exact misses mem ⟨2225055016594,1391569403904⟩ (by decide +kernel) n
  | ray27 n => exact misses mem ⟨2379673839250,1391569403904⟩ (by decide +kernel) n
  | ray28 n => exact misses mem ⟨2399057815186,1391569403904⟩ (by decide +kernel) n
  | ray29 n => exact misses mem ⟨5004055690642,2972033482752⟩ (by decide +kernel) n
  | ray30 n => exact misses mem ⟨6005282197906,4696546738176⟩ (by decide +kernel) n
  | ray31 n => exact misses mem ⟨6244781145490,5283615080448⟩ (by decide +kernel) n
  | ray32 n => exact misses mem ⟨6728384849554,4174708211712⟩ (by decide +kernel) n
  | ray33 n => exact misses mem ⟨7346860140178,4174708211712⟩ (by decide +kernel) n
  | ray34 n => exact misses mem ⟨7482094986898,4174708211712⟩ (by decide +kernel) n
  | ray35 n => exact misses mem ⟨8005986172306,5283615080448⟩ (by decide +kernel) n
  | ray36 n => exact misses mem ⟨8100570277522,4174708211712⟩ (by decide +kernel) n
  | ray37 n => exact misses mem ⟨8896099005586,5283615080448⟩ (by decide +kernel) n
  | ray38 n => exact misses mem ⟨11101833147538,9393093476352⟩ (by decide +kernel) n
  | ray39 n => exact misses mem ⟨14232864306322,9393093476352⟩ (by decide +kernel) n
  | ray40 n => exact misses mem ⟨27023769890578,21134460321792⟩ (by decide +kernel) n
  | ray41 n => exact misses mem ⟨189640977565330,95105071448064⟩ (by decide +kernel) n
  | ray42 n => exact misses mem ⟨853384399043986,427972821516288⟩ (by decide +kernel) n
  | ray43 n => exact misses mem ⟨1517127820522642,760840571584512⟩ (by decide +kernel) n
private theorem no_inside {r : Ray} (mem : r∈roots) {a c : ℕ} (inside : Row314ConditionalInterior.Transition a c) : ¬In r c := by
  obtain ⟨_,f,rs,reg,g,h,n,_,eq⟩ := inside
  have ok : rs.all (fun z => clear z.gate.form)=true := by cases reg <;> decide +kernel
  rw [eq]
  exact misses mem g.gate.form (List.all_eq_true.mp ok g h) n

private def allows (f g : Form) := roots.all fun r =>
  disjoint g.constant g.slope r || entries.any (fun e => decide (e.root=r ∧ e.src=f ∧ e.dst=g))
private theorem epulls : entries.all (fun e => decide (e.reg.1<e.reg.2) &&
    pull e.dst.constant e.dst.slope e.root [e.reg])=true := by decide +kernel
private theorem cpulls : certs.all (fun z => decide (z.index.1<z.index.2) &&
    pull (par z.e).1 (par z.e).2 (z.licence.constant,z.licence.slope) [z.index])=true := by decide +kernel
private theorem lands : certs.all (fun z => decide (land z ∈ bands z.e.root))=true := by decide +kernel
private theorem parameter {r : Ray} {n : ℕ} (small : r.1<r.2) (on : In r n) :
    n=r.1+r.2*(n/r.2) := by
  have h : n%r.2=r.1 := on.trans (Nat.mod_eq_of_lt small)
  rw [←h,Nat.mod_add_div]

private theorem in_carry {r : Ray} (hr : r∈roots) {f g : Form} (ok : allows f g=true) (n : ℕ)
    (source : CheapSix (value f n)) (on : In r (value g n)) :
    ∃ s∈bands r, ∃ j, value g n=atLine s j := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok r hr) with away | found
  · exact (disjoint_sound away n on).elim
  obtain ⟨e,he,eqs⟩ := List.any_eq_true.mp found
  obtain ⟨er,ef,eg⟩ := of_decide_eq_true eqs
  subst r; subst f; subst g
  obtain ⟨small,good⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp epulls e he)
  obtain ⟨q,hq,hon⟩ := pull_sound good on
  rw [List.mem_singleton.mp hq] at hon
  have split := parameter (of_decide_eq_true small) hon
  let k := n/e.reg.2
  have sourceEq : value e.src n=atLine (par e) k := by
    calc
      _ = e.src.constant+e.src.slope*(e.reg.1+e.reg.2*k) := congrArg (fun a => value e.src a) split
      _ = _ := by unfold atLine par value; ring
  have onPar : In (par e) (value e.src n) := by rw [sourceEq];unfold In atLine;simp
  obtain ⟨z,hz,hze,a,paid⟩ := licensed he source onPar
  subst e
  have onLic : In (z.licence.constant,z.licence.slope) (atLine (par z.e) k) := by
    rw [←sourceEq,paid]
    unfold In value
    simp
  obtain ⟨below,goodZ⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cpulls z hz)
  obtain ⟨p,hp,inside⟩ := pull_sound goodZ onLic
  rw [List.mem_singleton.mp hp] at inside
  have sK := parameter (of_decide_eq_true below) inside
  refine ⟨land z,of_decide_eq_true (List.all_eq_true.mp lands z hz),k/z.index.2,?_⟩
  calc
    _ = z.e.dst.constant+z.e.dst.slope*(z.e.reg.1+z.e.reg.2*(z.index.1+z.index.2*(k/z.index.2))) := by
      rw [←sK]
      exact congrArg (fun a => value z.e.dst a) split
    _ = _ := by simp only [land,atLine,value]; ring

private theorem carry {r : Ray} (hr : r∈roots) {a c : ℕ} (cheap : CheapSix a)
    (edge : Row314CarrySix.Edge a c) (on : In r c) : ∃ s∈bands r, ∃ j, c=atLine s j := by
  obtain ⟨f,gs,reg,g,mem,n,src,dst⟩ := edge
  have ok : gs.all (fun x => allows f x.form)=true := by cases reg <;> decide +kernel
  rw [dst]
  exact in_carry hr (List.all_eq_true.mp ok g mem) n (src ▸ cheap) (dst ▸ on)

/-- The entire two raw axes have a finite list of 11 and 5 physical representatives. -/
theorem shield {r : Ray} (hr : r∈roots) (t : ℕ) (held : Shield (atLine r t)) :
    ∃ s∈bands r, ∃ j, atLine r t=atLine s j := by
  have on : In r (atLine r t) := by unfold In atLine; simp
  cases held with
  | seed _ route =>
    rcases route with start | ⟨a,cheap,edge⟩
    · exact (no_direct hr start on).elim
    · exact carry hr cheap edge on
  | next _ interior => exact (no_inside hr interior on).elim

private theorem valid {r : Ray} (hr : r∈roots) (t : ℕ) : 0<atLine r t ∧ atLine r t%9=1 := by
  change r∈[(3961234,18874368),(9527698,18874368)] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> unfold atLine <;> constructor <;> omega

theorem active {r : Ray} (hr : r∈roots) (t : ℕ) (ac : Active old (atLine r t)) :
    ∃ s∈bands r, ∃ j, atLine r t=atLine s j :=
  shield hr t (Row314SignedSingleCarry.active_shield ac (Row314SignedThreeUnmarked.no_discount Extra r hr t))

/-- Cover the physical representative with its original induction hypothesis. -/
theorem of_bands {r : Ray} (hr : r∈roots) (t : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (below : Below old P (atLine r t))
    (source : ∀ s∈bands r, ∀ j, Below old P (atLine s j) → Q P (atLine s j)) : Q P (atLine r t) := by
  classical
  by_contra bad
  obtain ⟨s,mem,j,eq⟩ := active hr t ⟨valid hr t,P,inv,below,bad⟩
  rw [eq] at below bad
  exact bad (source s mem j below)

private def within (r s : Ray) := decide (r.1+r.2*((s.1-r.1)/r.2)=s.1 ∧ r.2*(s.2/r.2)=s.2)
private theorem within_sound {r s : Ray} (ok : within r s=true) (j : ℕ) :
    ∃ k, atLine s j=atLine r k := by
  obtain ⟨start,step⟩ := of_decide_eq_true ok
  refine ⟨(s.1-r.1)/r.2+(s.2/r.2)*j,?_⟩
  unfold atLine
  rw [Nat.mul_add, ←Nat.mul_assoc, ←Nat.add_assoc,start,step]

private theorem partition : roots.all (fun r => (bands r).all (fun s => decide (s∈pending) || signed.any (fun row => within row s)))=true := by decide +kernel

/-- Five named signed rows and ten physical progressions suffice on the two full axes. -/
theorem of_ten {r : Ray} (hr : r∈roots) (t : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (below : Below old P (atLine r t))
    (known : ∀ a∈signed, ∀ j, Below old P (atLine a j) → Q P (atLine a j))
    (ten : ∀ a∈pending, ∀ j, Below old P (atLine a j) → Q P (atLine a j)) : Q P (atLine r t) := by
  apply of_bands hr t inv below
  intro s hs j oldBelow
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp partition r hr) s hs) with paid | inherited
  · exact ten s (of_decide_eq_true paid) j oldBelow
  obtain ⟨a,ha,inc⟩ := List.any_eq_true.mp inherited
  obtain ⟨k,eq⟩ := within_sound inc j
  rw [eq] at oldBelow ⊢
  exact known a ha k oldBelow


def row78 : Ray := (28402066,37748736)
def lastThree : List Ray := [(25165477243347346,54780521154084864),(1466482251882898,1711891286065152),(15663143190618514,27390260577042432)]
def seven : List Ray := pending.take 7
def rightRows : List Ray := [row78,(47276434,75497472),(160522642,301989888)]
private theorem row78_split : (bands (9527698,18874368)).all (fun s => decide (s∈lastThree) || disjoint s.1 s.2 row78)=true := by decide +kernel

/-- Exactly three original progression callbacks suffice for the entire signed (7,8) row. -/
theorem row78_of_three (t : ℕ) {P : ℕ → Prop} (inv : Inv P) (below : Below old P (atLine row78 t))
    (first : ∀ j, Below old P (25165477243347346+54780521154084864*j) → Q P (25165477243347346+54780521154084864*j))
    (second : ∀ j, Below old P (1466482251882898+1711891286065152*j) → Q P (1466482251882898+1711891286065152*j))
    (third : ∀ j, Below old P (15663143190618514+27390260577042432*j) → Q P (15663143190618514+27390260577042432*j)) : Q P (atLine row78 t) := by
  classical
  by_contra bad
  have eq : atLine row78 t=atLine (9527698,18874368) (1+2*t) := by unfold row78 atLine; omega
  have ac : Active old (atLine row78 t) := ⟨⟨by unfold row78 atLine;omega,by unfold row78 atLine;omega⟩,P,inv,below,bad⟩
  rw [eq] at ac
  obtain ⟨s,mem,j,h⟩ := active (r:=(9527698,18874368)) (by decide +kernel) (1+2*t) ac
  have address := eq.trans h
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp row78_split s mem) with inside | away
  · have hs : s∈lastThree := of_decide_eq_true inside
    rw [address] at below bad
    simp only [lastThree,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact bad (first j below)
    · exact bad (second j below)
    · exact bad (third j below)
  · have on : In row78 (atLine s j) := by rw [←address];unfold In atLine;simp
    exact disjoint_sound away j on

private theorem last_split : pending.all (fun a => decide (a∈seven) || within row78 a)=true := by decide +kernel

/-- A full (7,8) callback leaves seven physical representatives, all in signed (6,9). -/
theorem of_seven {r : Ray} (hr : r∈roots) (t : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (below : Below old P (atLine r t))
    (known : ∀ a∈signed, ∀ j, Below old P (atLine a j) → Q P (atLine a j))
    (row : ∀ j, Below old P (atLine row78 j) → Q P (atLine row78 j))
    (rest : ∀ a∈seven, ∀ j, Below old P (atLine a j) → Q P (atLine a j)) : Q P (atLine r t) := by
  apply of_ten hr t inv below known
  intro a ha j oldBelow
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp last_split a ha) with direct | inherits
  · exact rest a (of_decide_eq_true direct) j oldBelow
  obtain ⟨k,eq⟩ := within_sound inherits j
  rw [eq] at oldBelow ⊢
  exact row k oldBelow

private theorem right_split : (bands (9527698,18874368)).all (fun s => rightRows.any (fun r => within r s))=true := by decide +kernel

/-- The full 16541 class depends only on signed (7,8), (7,9) and (7,11). -/
theorem right_of_rows (t : ℕ) {P : ℕ → Prop} (inv : Inv P) (below : Below old P (9527698+18874368*t))
    (known : ∀ a∈rightRows, ∀ j, Below old P (atLine a j) → Q P (atLine a j)) : Q P (9527698+18874368*t) := by
  apply of_bands (r:=(9527698,18874368)) (by decide +kernel) t inv below
  intro s hs j oldBelow
  obtain ⟨r,hr,inc⟩ := List.any_eq_true.mp (List.all_eq_true.mp right_split s hs)
  obtain ⟨k,eq⟩ := within_sound inc j
  rw [eq] at oldBelow ⊢
  exact known r hr k oldBelow

#print axioms row78_of_three
#print axioms of_seven
#print axioms right_of_rows

#print axioms shield
#print axioms active
#print axioms of_bands
#print axioms of_ten
end CollatzConjecture.Row314SignedTwoParentSection
