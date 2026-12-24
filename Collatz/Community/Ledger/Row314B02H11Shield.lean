import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314B02H11Shield
open ThreeHeightSixGateCertificates (Form value)
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound pull pull_sound)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
set_option maxRecDepth 90000
set_option maxHeartbeats 120000000

private def row : Ray := (4640914,9437184)
private structure Entry where
  src : Form
  dst : Form
  reg : Ray
  deriving DecidableEq

private def e0 : Entry := ⟨⟨1526194,1119744⟩,⟨80106942610,58773123072⟩,⟨250,256⟩⟩
private def e1 : Entry := ⟨⟨1899442,1119744⟩,⟨99697983634,58773123072⟩,⟨79,256⟩⟩
private def e2 : Entry := ⟨⟨13184434,10077696⟩,⟨21625767442,16529940864⟩,⟨1991,8192⟩⟩
private def e3 : Entry := ⟨⟨2056114,1119744⟩,⟨15176431954,8264970432⟩,⟨8287,16384⟩⟩
private def e4 : Entry := ⟨⟨2166706,1119744⟩,⟨37908684946,19591041024⟩,⟨59,256⟩⟩
private def e5 : Entry := ⟨⟨17350066,10077696⟩,⟨33728528530,19591041024⟩,⟨77,256⟩⟩
private def e6 : Entry := ⟨⟨34187698,30233088⟩,⟨6230707858,5509980288⟩,⟨3716,8192⟩⟩
private def e7 : Entry := ⟨⟨150115762,90699264⟩,⟨492454744210,297538935552⟩,⟨2880,4096⟩⟩
private def entries : List Entry := [e0,e1,e2,e3,e4,e5,e6,e7]
private def parentRay (e : Entry) : Ray :=
  (value e.src e.reg.1, e.src.slope*e.reg.2)

private structure Ticket where
  edge : Entry
  licence : Form
  liftReg : Ray
  buyer : Ray
  deriving DecidableEq

/-- Natural first term and stride of the thirteen physical buyer progressions. -/
def buyers : List Ray := [
  ⟨10155723135045778,61628086298345472⟩,
  ⟨29534867459330194,246512345193381888⟩,
  ⟨145689366048985234,493024690386763776⟩,
  ⟨247354644153946258,493024690386763776⟩,
  ⟨30698418567827602,61628086298345472⟩,
  ⟨111705649190457490,246512345193381888⟩,
  ⟨83013080691691666,493024690386763776⟩,
  ⟨474372492973494418,493024690386763776⟩,
  ⟨246214267702268050,277326388342554624⟩,
  ⟨16239699611794,80244904034304⟩,
  ⟨3707505285189778,20542695432781824⟩,
  ⟨361489440535138450,657366253849018368⟩,
  ⟨55631321960468626,328683126924509184⟩]
def Candidate (c : ℕ) : Prop := ∃ r ∈ buyers, ∃ j : ℕ, c=r.1+r.2*j

private def tickets : List Ticket := [
  ⟨e0,⟨5044880818,4831838208⟩,⟨674,4096⟩,⟨10155723135045778,61628086298345472⟩⟩,
  ⟨e0,⟨21531641266,19327352832⟩,⟨1962,16384⟩,⟨29534867459330194,246512345193381888⟩⟩,
  ⟨e0,⟨69840586162,38654705664⟩,⟨9682,32768⟩,⟨145689366048985234,493024690386763776⟩⟩,
  ⟨e0,⟨112684221874,38654705664⟩,⟨16439,32768⟩,⟨247354644153946258,493024690386763776⟩⟩,
  ⟨e1,⟨5044880818,4831838208⟩,⟨2040,4096⟩,⟨30698418567827602,61628086298345472⟩⟩,
  ⟨e1,⟨21531641266,19327352832⟩,⟨7424,16384⟩,⟨111705649190457490,246512345193381888⟩⟩,
  ⟨e1,⟨112684221874,38654705664⟩,⟨5517,32768⟩,⟨83013080691691666,493024690386763776⟩⟩,
  ⟨e1,⟨69840586162,38654705664⟩,⟨31528,32768⟩,⟨474372492973494418,493024690386763776⟩⟩,
  ⟨e2,⟨127510779826,77309411328⟩,⟨1818,2048⟩,⟨246214267702268050,277326388342554624⟩⟩,
  ⟨e4,⟨78848434,56623104⟩,⟨3,16⟩,⟨16239699611794,80244904034304⟩⟩,
  ⟨e4,⟨8968675762,4831838208⟩,⟨739,4096⟩,⟨3707505285189778,20542695432781824⟩⟩,
  ⟨e4,⟨251577442738,154618822656⟩,⟨72077,131072⟩,⟨361489440535138450,657366253849018368⟩⟩,
  ⟨e5,⟨89762384818,77309411328⟩,⟨11092,65536⟩,⟨55631321960468626,328683126924509184⟩⟩]
private def covers (e : Entry) (f : Form) : Bool :=
  disjoint f.constant f.slope (parentRay e) ||
    tickets.any (fun t => decide (t.edge=e ∧ t.licence=f))
private def safe (f : Form) : Bool := entries.all fun e => covers e f

private def Receipt (e : Entry) (c : ℕ) : Prop :=
  ∃ t ∈ tickets, t.edge=e ∧ ∃ k, c=value t.licence k

private theorem permits {e : Entry} (member : e∈entries) {z : ℕ} (on : In (parentRay e) z)
    (f : Form) (ok : safe f=true) (n : ℕ) (eq : z=value f n := by rfl) : Receipt e z := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok e member) with away | found
  · rw [eq] at on
    exact (disjoint_sound away n on).elim
  obtain ⟨q,hq,eqs⟩ := List.any_eq_true.mp found
  obtain ⟨he,hf⟩ := of_decide_eq_true eqs
  exact ⟨q,hq,he,n,by rw [hf]; exact eq⟩

private theorem licensed {e : Entry} (member : e∈entries) {c : ℕ} (pay : CheapSix c)
    (on : In (parentRay e) c) : Receipt e c := by
  rcases pay with donor | ⟨_,_,carry⟩ | image
  · obtain ⟨_,rs,reg,a,used,n,hit⟩ := donor
    have ok : rs.all (fun q => safe q.gate.form)=true := by cases reg <;> decide +kernel
    exact permits member on _ (List.all_eq_true.mp ok a used) n hit
  · obtain ⟨f,gs,reg,g,used,n,_,hit⟩ := carry
    have ok : gs.all (fun q => safe q.form)=true := by cases reg <;> decide +kernel
    exact permits member on _ (List.all_eq_true.mp ok g used) n hit
  · cases image with
    | ray0 n _ => exact permits member on ⟨123919282,63700992⟩ (by decide +kernel) n
    | ray1 n _ => exact permits member on ⟨146867122,75497472⟩ (by decide +kernel) n
    | ray2 n _ => exact permits member on ⟨363106738,339738624⟩ (by decide +kernel) n
    | ray3 n _ => exact permits member on ⟨610846642,362797056⟩ (by decide +kernel) n
    | ray4 n _ => exact permits member on ⟨1601921458,1207959552⟩ (by decide +kernel) n
    | ray5 n _ => exact permits member on ⟨2316852658,1811939328⟩ (by decide +kernel) n
    | ray6 n _ => exact permits member on ⟨3604323250,2717908992⟩ (by decide +kernel) n
    | ray7 n _ => exact permits member on ⟨3672876466,2717908992⟩ (by decide +kernel) n
    | ray8 n _ => exact permits member on ⟨4593941938,3623878656⟩ (by decide +kernel) n
    | ray9 n _ => exact permits member on ⟨6107508658,3057647616⟩ (by decide +kernel) n
    | ray10 n _ => exact permits member on ⟨6436764082,4831838208⟩ (by decide +kernel) n
    | ray11 n _ => exact permits member on ⟨7422300082,5804752896⟩ (by decide +kernel) n
    | ray12 n _ => exact permits member on ⟨10042519474,6879707136⟩ (by decide +kernel) n
    | ray13 n _ => exact permits member on ⟨14119604146,9663676416⟩ (by decide +kernel) n

private theorem no_direct {c : ℕ} (named : Row314RepriceLower.DirectImages c) : ¬In row c := by
  cases named with
  | ray0 n => exact disjoint_sound (r:=row) (a:=(⟨169400530,143327232⟩ : Form).constant) (d:=(⟨169400530,143327232⟩ : Form).slope) (by decide +kernel) n
  | ray1 n => exact disjoint_sound (r:=row) (a:=(⟨217176274,143327232⟩ : Form).constant) (d:=(⟨217176274,143327232⟩ : Form).slope) (by decide +kernel) n
  | ray2 n => exact disjoint_sound (r:=row) (a:=(⟨301156498,254803968⟩ : Form).constant) (d:=(⟨301156498,254803968⟩ : Form).slope) (by decide +kernel) n
  | ray3 n => exact disjoint_sound (r:=row) (a:=(⟨386091154,254803968⟩ : Form).constant) (d:=(⟨386091154,254803968⟩ : Form).slope) (by decide +kernel) n
  | ray4 n => exact disjoint_sound (r:=row) (a:=(⟨5086988434,4831838208⟩ : Form).constant) (d:=(⟨5086988434,4831838208⟩ : Form).slope) (by decide +kernel) n
  | ray5 n => exact disjoint_sound (r:=row) (a:=(⟨5144340754,2579890176⟩ : Form).constant) (d:=(⟨5144340754,2579890176⟩ : Form).slope) (by decide +kernel) n
  | ray6 n => exact disjoint_sound (r:=row) (a:=(⟨23149533394,11609505792⟩ : Form).constant) (d:=(⟨23149533394,11609505792⟩ : Form).slope) (by decide +kernel) n
  | ray7 n => exact disjoint_sound (r:=row) (a:=(⟨41154726034,20639121408⟩ : Form).constant) (d:=(⟨41154726034,20639121408⟩ : Form).slope) (by decide +kernel) n
  | ray8 n => exact disjoint_sound (r:=row) (a:=(⟨94931992018,77309411328⟩ : Form).constant) (d:=(⟨94931992018,77309411328⟩ : Form).slope) (by decide +kernel) n
  | ray9 n => exact disjoint_sound (r:=row) (a:=(⟨136744552594,77309411328⟩ : Form).constant) (d:=(⟨136744552594,77309411328⟩ : Form).slope) (by decide +kernel) n
  | ray10 n => exact disjoint_sound (r:=row) (a:=(⟨154156157074,77309411328⟩ : Form).constant) (d:=(⟨154156157074,77309411328⟩ : Form).slope) (by decide +kernel) n
  | ray11 n => exact disjoint_sound (r:=row) (a:=(⟨161728380370,154618822656⟩ : Form).constant) (d:=(⟨161728380370,154618822656⟩ : Form).slope) (by decide +kernel) n
  | ray12 n => exact disjoint_sound (r:=row) (a:=(⟨173067324562,97844723712⟩ : Form).constant) (d:=(⟨173067324562,97844723712⟩ : Form).slope) (by decide +kernel) n
  | ray13 n => exact disjoint_sound (r:=row) (a:=(⟨200822465746,173946175488⟩ : Form).constant) (d:=(⟨200822465746,173946175488⟩ : Form).slope) (by decide +kernel) n
  | ray14 n => exact disjoint_sound (r:=row) (a:=(⟨280554874066,173946175488⟩ : Form).constant) (d:=(⟨280554874066,173946175488⟩ : Form).slope) (by decide +kernel) n
  | ray15 n => exact disjoint_sound (r:=row) (a:=(⟨357017716882,309237645312⟩ : Form).constant) (d:=(⟨357017716882,309237645312⟩ : Form).slope) (by decide +kernel) n
  | ray16 n => exact disjoint_sound (r:=row) (a:=(⟨498764220562,309237645312⟩ : Form).constant) (d:=(⟨498764220562,309237645312⟩ : Form).slope) (by decide +kernel) n
  | ray17 n => exact disjoint_sound (r:=row) (a:=(⟨1112012375698,660451885056⟩ : Form).constant) (d:=(⟨1112012375698,660451885056⟩ : Form).slope) (by decide +kernel) n
  | ray18 n => exact disjoint_sound (r:=row) (a:=(⟨1387729143442,1174136684544⟩ : Form).constant) (d:=(⟨1387729143442,1174136684544⟩ : Form).slope) (by decide +kernel) n
  | ray19 n => exact disjoint_sound (r:=row) (a:=(⟨1451960903314,1391569403904⟩ : Form).constant) (d:=(⟨1451960903314,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray20 n => exact disjoint_sound (r:=row) (a:=(⟨1471344879250,1391569403904⟩ : Form).constant) (d:=(⟨1471344879250,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray21 n => exact disjoint_sound (r:=row) (a:=(⟨1625963701906,1391569403904⟩ : Form).constant) (d:=(⟨1625963701906,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray22 n => exact disjoint_sound (r:=row) (a:=(⟨1761198548626,1391569403904⟩ : Form).constant) (d:=(⟨1761198548626,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray23 n => exact disjoint_sound (r:=row) (a:=(⟨1779108038290,1174136684544⟩ : Form).constant) (d:=(⟨1779108038290,1174136684544⟩ : Form).slope) (by decide +kernel) n
  | ray24 n => exact disjoint_sound (r:=row) (a:=(⟨1779342873490,1391569403904⟩ : Form).constant) (d:=(⟨1779342873490,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray25 n => exact disjoint_sound (r:=row) (a:=(⟨2089820169874,1391569403904⟩ : Form).constant) (d:=(⟨2089820169874,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray26 n => exact disjoint_sound (r:=row) (a:=(⟨2225055016594,1391569403904⟩ : Form).constant) (d:=(⟨2225055016594,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray27 n => exact disjoint_sound (r:=row) (a:=(⟨2379673839250,1391569403904⟩ : Form).constant) (d:=(⟨2379673839250,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray28 n => exact disjoint_sound (r:=row) (a:=(⟨2399057815186,1391569403904⟩ : Form).constant) (d:=(⟨2399057815186,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray29 n => exact disjoint_sound (r:=row) (a:=(⟨5004055690642,2972033482752⟩ : Form).constant) (d:=(⟨5004055690642,2972033482752⟩ : Form).slope) (by decide +kernel) n
  | ray30 n => exact disjoint_sound (r:=row) (a:=(⟨6005282197906,4696546738176⟩ : Form).constant) (d:=(⟨6005282197906,4696546738176⟩ : Form).slope) (by decide +kernel) n
  | ray31 n => exact disjoint_sound (r:=row) (a:=(⟨6244781145490,5283615080448⟩ : Form).constant) (d:=(⟨6244781145490,5283615080448⟩ : Form).slope) (by decide +kernel) n
  | ray32 n => exact disjoint_sound (r:=row) (a:=(⟨6728384849554,4174708211712⟩ : Form).constant) (d:=(⟨6728384849554,4174708211712⟩ : Form).slope) (by decide +kernel) n
  | ray33 n => exact disjoint_sound (r:=row) (a:=(⟨7346860140178,4174708211712⟩ : Form).constant) (d:=(⟨7346860140178,4174708211712⟩ : Form).slope) (by decide +kernel) n
  | ray34 n => exact disjoint_sound (r:=row) (a:=(⟨7482094986898,4174708211712⟩ : Form).constant) (d:=(⟨7482094986898,4174708211712⟩ : Form).slope) (by decide +kernel) n
  | ray35 n => exact disjoint_sound (r:=row) (a:=(⟨8005986172306,5283615080448⟩ : Form).constant) (d:=(⟨8005986172306,5283615080448⟩ : Form).slope) (by decide +kernel) n
  | ray36 n => exact disjoint_sound (r:=row) (a:=(⟨8100570277522,4174708211712⟩ : Form).constant) (d:=(⟨8100570277522,4174708211712⟩ : Form).slope) (by decide +kernel) n
  | ray37 n => exact disjoint_sound (r:=row) (a:=(⟨8896099005586,5283615080448⟩ : Form).constant) (d:=(⟨8896099005586,5283615080448⟩ : Form).slope) (by decide +kernel) n
  | ray38 n => exact disjoint_sound (r:=row) (a:=(⟨11101833147538,9393093476352⟩ : Form).constant) (d:=(⟨11101833147538,9393093476352⟩ : Form).slope) (by decide +kernel) n
  | ray39 n => exact disjoint_sound (r:=row) (a:=(⟨14232864306322,9393093476352⟩ : Form).constant) (d:=(⟨14232864306322,9393093476352⟩ : Form).slope) (by decide +kernel) n
  | ray40 n => exact disjoint_sound (r:=row) (a:=(⟨27023769890578,21134460321792⟩ : Form).constant) (d:=(⟨27023769890578,21134460321792⟩ : Form).slope) (by decide +kernel) n
  | ray41 n => exact disjoint_sound (r:=row) (a:=(⟨189640977565330,95105071448064⟩ : Form).constant) (d:=(⟨189640977565330,95105071448064⟩ : Form).slope) (by decide +kernel) n
  | ray42 n => exact disjoint_sound (r:=row) (a:=(⟨853384399043986,427972821516288⟩ : Form).constant) (d:=(⟨853384399043986,427972821516288⟩ : Form).slope) (by decide +kernel) n
  | ray43 n => exact disjoint_sound (r:=row) (a:=(⟨1517127820522642,760840571584512⟩ : Form).constant) (d:=(⟨1517127820522642,760840571584512⟩ : Form).slope) (by decide +kernel) n

private theorem no_inside {a c : ℕ} (inside : Row314ConditionalInterior.Transition a c) : ¬In row c := by
  obtain ⟨_,f,rs,reg,g,mem,n,_,eq⟩ := inside
  have ok : rs.all (fun x => disjoint x.gate.form.constant x.gate.form.slope row)=true := by
    cases reg <;> decide +kernel
  rw [eq]
  exact disjoint_sound (List.all_eq_true.mp ok g mem) n

private def allowed (f g : Form) : Bool :=
  disjoint g.constant g.slope row || entries.any fun e => decide (e.src=f ∧ e.dst=g)

private theorem pulls : entries.all (fun e => decide (e.reg.1<e.reg.2) &&
    pull e.dst.constant e.dst.slope row [e.reg])=true := by decide +kernel

private def target (e : Entry) (q : Ray) : Ray :=
  (value e.dst (e.reg.1+e.reg.2*q.1),e.dst.slope*(e.reg.2*q.2))

private theorem certify : tickets.all (fun z =>
    decide (z.liftReg.1 < z.liftReg.2 ∧ z.buyer ∈ buyers ∧ z.buyer=target z.edge z.liftReg) &&
    pull (parentRay z.edge).1 (parentRay z.edge).2 (z.licence.constant,z.licence.slope) [z.liftReg])=true := by
  decide +kernel

private theorem parameter {a d n : ℕ} {r dest : Ray} (small : r.1 < r.2)
    (ok : pull a d dest [r]=true) (on : In dest (a+d*n)) : ∃ k, n=r.1+r.2*k := by
  obtain ⟨x,mem,hn⟩ := pull_sound ok on
  have hx : x=r := List.mem_singleton.mp mem
  rw [hx] at hn
  have rem : n%r.2=r.1 := hn.trans (Nat.mod_eq_of_lt small)
  exact ⟨n/r.2, by rw [←rem,Nat.mod_add_div]⟩

private theorem in_carry {f g : Form} (allowedPair : allowed f g=true) (n : ℕ)
    (source : CheapSix (value f n)) (on : In row (value g n)) : Candidate (value g n) := by
  rcases Bool.or_eq_true_iff.mp allowedPair with away | found
  · exact (disjoint_sound away n on).elim
  obtain ⟨e,hm,eqs⟩ := List.any_eq_true.mp found
  obtain ⟨hs,hd⟩ := of_decide_eq_true eqs
  subst f; subst g
  obtain ⟨small,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp pulls e hm)
  obtain ⟨k,hk⟩ := parameter (of_decide_eq_true small) ok on
  have sourceEq : value e.src n=(parentRay e).1+(parentRay e).2*k := by
    calc
      _ = value e.src (e.reg.1+e.reg.2*k) := congrArg (fun j => value e.src j) hk
      _ = _ := by unfold parentRay value; ring
  have hsOn : In (parentRay e) (value e.src n) := by rw [sourceEq]; unfold In; simp
  obtain ⟨z,hz,he,l,hl⟩ := licensed hm source hsOn
  subst e
  obtain ⟨za,check⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp certify z hz)
  obtain ⟨lt,listed,zt⟩ := of_decide_eq_true za
  have licOn : In (z.licence.constant,z.licence.slope) ((parentRay z.edge).1+(parentRay z.edge).2*k) := by
    rw [←sourceEq,hl]
    unfold In value
    simp
  obtain ⟨j,hj⟩ := parameter lt check licOn
  refine ⟨z.buyer,listed,j,?_⟩
  rw [hk,hj,zt]
  unfold target value
  ring

private theorem licensed_edge {a c : ℕ} (cheap : CheapSix a) (edge : Row314CarrySix.Edge a c)
    (on : In row c) : Candidate c := by
  obtain ⟨f,gs,reg,g,mem,n,src,dst⟩ := edge
  have ok : gs.all (fun x => allowed f x.form)=true := by cases reg <;> decide +kernel
  rw [dst]
  exact in_carry (List.all_eq_true.mp ok g mem) n (src ▸ cheap) (dst ▸ on)

private theorem only {c : ℕ} (held : Shield c) (on : In row c) :
    Candidate c := by
  cases held with
  | seed _ route =>
    rcases route with start | ⟨a,cheap,edge⟩
    · exact (no_direct start on).elim
    · exact licensed_edge cheap edge on
  | next _ interior => exact (no_inside interior on).elim

/-- Every natural parameter in original Shield lies on a listed buyer progression. -/
theorem support (t : ℕ) (held : Shield (4640914+9437184*t)) : Candidate (4640914+9437184*t) :=
  only held (by unfold row In; simp)

theorem roster : buyers.length=13 := rfl

#print axioms support
#print axioms roster
end CollatzConjecture.Row314B02H11Shield
