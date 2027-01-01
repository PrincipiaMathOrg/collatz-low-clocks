import Collatz.Community.Ledger.Row314SignedThreeGuards

namespace CollatzConjecture.Row314Signed610Shield
open ThreeHeightSixGateCertificates (Form value)
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound pull pull_sound)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
set_option maxRecDepth 90000
set_option maxHeartbeats 120000000

private def row : Ray := (22835602,75497472)
private def lic0 : Form := ⟨494206507954,309237645312⟩
private def lic1 : Form := ⟨490648689586,347892350976⟩
private structure Entry where
  src : Form
  dst : Form
  reg : Ray
  deriving DecidableEq
private def entries : List Entry := [
  ⟨⟨5240242,3359232⟩,⟨3820136338,2448880128⟩,⟨7629,16384⟩⟩,
  ⟨⟨1152946,1119744⟩,⟨1120663954,1088391168⟩,⟨3583,4096⟩⟩,
  ⟨⟨13078450,10077696⟩,⟨9534189970,7346640384⟩,⟨9824,16384⟩⟩,
  ⟨⟨13184434,10077696⟩,⟨21625767442,16529940864⟩,⟨8541,65536⟩⟩,
  ⟨⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,⟨1456,2048⟩⟩,
  ⟨⟨2056114,1119744⟩,⟨15176431954,8264970432⟩,⟨70539,131072⟩⟩,
  ⟨⟨34187698,30233088⟩,⟨6230707858,5509980288⟩,⟨23366,65536⟩⟩,
  ⟨⟨150115762,90699264⟩,⟨492454744210,297538935552⟩,⟨3699,32768⟩⟩]
private def actual : Entry := ⟨⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,⟨1456,2048⟩⟩
private def parentRay (e : Entry) : Ray :=
  (value e.src e.reg.1,e.src.slope*e.reg.2)
private def regions := entries.map parentRay
private def special : Ray := (44062268338,61917364224)
private def covers (r : Ray) (f : Form) : Bool :=
  disjoint f.constant f.slope r || decide (r=special ∧ (f=lic0 ∨ f=lic1))
private def safe (f : Form) : Bool := regions.all fun r => covers r f

private theorem permits {r : Ray} (member : r∈regions) {z : ℕ} (on : In r z)
    (f : Form) (ok : safe f=true) (n : ℕ) (eq : z=value f n := by rfl) :
    r=special ∧ ((∃ k, z=value lic0 k) ∨ (∃ k, z=value lic1 k)) := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok r member) with away | eqs
  · rw [eq] at on
    exact (disjoint_sound away n on).elim
  obtain ⟨sr,sf⟩ := of_decide_eq_true eqs
  refine ⟨sr,?_⟩
  rcases sf with left | right
  · exact Or.inl ⟨n,by rw [←left]; exact eq⟩
  · exact Or.inr ⟨n,by rw [←right]; exact eq⟩

private theorem licensed {r : Ray} (member : r∈regions) {c : ℕ} (pay : CheapSix c)
    (on : In r c) : r=special ∧ ((∃ k, c=value lic0 k) ∨ (∃ k, c=value lic1 k)) := by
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

private theorem in_carry {f g : Form} (allowedPair : allowed f g=true) (n : ℕ)
    (source : CheapSix (value f n)) (on : In row (value g n)) :
    (∃ j, value g n=218274722214861107602+319479999370622926848*j) ∨ (∃ j, value g n=36451525551569269138+39934999921327865856*j) := by
  rcases Bool.or_eq_true_iff.mp allowedPair with away | found
  · exact (disjoint_sound away n on).elim
  obtain ⟨e,hm,eqs⟩ := List.any_eq_true.mp found
  obtain ⟨hs,hd⟩ := of_decide_eq_true eqs
  subst f; subst g
  obtain ⟨small,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp pulls e hm)
  obtain ⟨x,hx,hn⟩ := pull_sound ok on
  have xe : x=e.reg := List.mem_singleton.mp hx
  rw [xe] at hn
  have nr : n%e.reg.2=e.reg.1 := hn.trans (Nat.mod_eq_of_lt (of_decide_eq_true small))
  have split : n=e.reg.1+e.reg.2*(n/e.reg.2) := by rw [←nr,Nat.mod_add_div]
  have sourceEq : value e.src n=(parentRay e).1+(parentRay e).2*(n/e.reg.2) := by
    calc
      _ = e.src.constant+e.src.slope*(e.reg.1+e.reg.2*(n/e.reg.2)) := congrArg (fun k => value e.src k) split
      _ = _ := by unfold parentRay value; ring
  have hsOn : In (parentRay e) (value e.src n) := by
    rw [sourceEq]
    unfold In
    simp
  have member : parentRay e ∈ regions := List.mem_map.mpr ⟨e,hm,rfl⟩
  obtain ⟨only,test⟩ := licensed member source hsOn
  have uniq : entries.all (fun x => decide (parentRay x=special → x=actual))=true := by decide +kernel
  have eqActual : e=actual := (of_decide_eq_true (List.all_eq_true.mp uniq e hm)) only
  subst e
  obtain ⟨q,hq⟩ : ∃ q, n=1456+2048*q := ⟨n/2048,split⟩
  rcases test with ⟨k,hk⟩ | ⟨k,hk⟩
  · left
    have onLic : In (494206507954,309237645312) (44062268338+61917364224*q) := by
      change 42892210+30233088*n=494206507954+309237645312*k at hk
      rw [hq] at hk
      change (44062268338+61917364224*q)%309237645312=494206507954%309237645312
      have balance : 44062268338+61917364224*q=494206507954+309237645312*k := by omega
      rw [balance]
      simp
    have lift : pull 44062268338 61917364224 (494206507954,309237645312) [(22387,32768)]=true := by decide +kernel
    obtain ⟨r,mem,pos⟩ := pull_sound lift onLic
    have fixR : r=(22387,32768) := List.mem_singleton.mp mem
    rw [fixR] at pos
    change q%32768=22387%32768 at pos
    refine ⟨q/32768,?_⟩
    change 6753978904978+4760622968832*n=218274722214861107602+319479999370622926848*(q/32768)
    omega
  · right
    have onLic : In (490648689586,347892350976) (44062268338+61917364224*q) := by
      change 42892210+30233088*n=490648689586+347892350976*k at hk
      rw [hq] at hk
      change (44062268338+61917364224*q)%347892350976=490648689586%347892350976
      have balance : 44062268338+61917364224*q=490648689586+347892350976*k := by omega
      rw [balance]
      simp
    have lift : pull 44062268338 61917364224 (490648689586,347892350976) [(3738,4096)]=true := by decide +kernel
    obtain ⟨r,mem,pos⟩ := pull_sound lift onLic
    have fixR : r=(3738,4096) := List.mem_singleton.mp mem
    rw [fixR] at pos
    change q%4096=3738%4096 at pos
    refine ⟨q/4096,?_⟩
    change 6753978904978+4760622968832*n=36451525551569269138+39934999921327865856*(q/4096)
    omega

private theorem licensed_edge {a c : ℕ} (cheap : CheapSix a) (edge : Row314CarrySix.Edge a c)
    (on : In row c) : (∃ j, c=218274722214861107602+319479999370622926848*j) ∨ (∃ j, c=36451525551569269138+39934999921327865856*j) := by
  obtain ⟨f,gs,reg,g,mem,n,src,dst⟩ := edge
  have ok : gs.all (fun x => allowed f x.form)=true := by cases reg <;> decide +kernel
  rw [dst]
  exact in_carry (List.all_eq_true.mp ok g mem) n (src ▸ cheap) (dst ▸ on)

private theorem only {c : ℕ} (held : Shield c) (on : In row c) :
    (∃ j, c=218274722214861107602+319479999370622926848*j) ∨ (∃ j, c=36451525551569269138+39934999921327865856*j) := by
  cases held with
  | seed _ route =>
    rcases route with start | ⟨a,cheap,edge⟩
    · exact (no_direct start on).elim
    · exact licensed_edge cheap edge on
  | next _ interior => exact (no_inside interior on).elim

/-- The two physical buyer progressions allowed by Shield on signed row (6,10). -/
theorem support (t : ℕ) (held : Shield (22835602+75497472*t)) :
    (∃ j, 22835602+75497472*t=218274722214861107602+319479999370622926848*j) ∨ (∃ j, 22835602+75497472*t=36451525551569269138+39934999921327865856*j) :=
  only held (by unfold row In; simp)

theorem cofactor (t : ℕ) (held : Shield (22835602+75497472*t)) :
    (∃ j, t=2891152729125+4231664861184*j) ∨ (∃ j, t=482817829338+528958107648*j) := by
  rcases support t held with ⟨j,eqn⟩ | ⟨j,eqn⟩
  · exact Or.inl ⟨j,by omega⟩
  · exact Or.inr ⟨j,by omega⟩

#print axioms support
#print axioms cofactor
end CollatzConjecture.Row314Signed610Shield

namespace CollatzConjecture.Row314Signed610Guard
open Row314CommonRank (Below)
open Row314CriticalTransfer (Active Inv)
open Row314CriticalOriginal (old)
open ThreeLowPairRank (Q)
open private Discounted Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

def buyer (t : ℕ) : ℕ := 22835602+75497472*t

theorem unmarked (t : ℕ) : ¬Discounted (buyer t) := by
  have eq : buyer t=3961234+18874368*(1+4*t) := by unfold buyer; omega
  rw [eq]
  exact Row314SignedThreeUnmarked.no_discount Extra (3961234,18874368) (by decide +kernel) _

theorem active (t : ℕ) (a : Active old (buyer t)) : (∃ j,t=2891152729125+4231664861184*j) ∨ (∃ j,t=482817829338+528958107648*j) :=
  Row314Signed610Shield.cofactor t (Row314SignedSingleCarry.active_shield a (unmarked t))

theorem of_carries (t : ℕ) {P : ℕ → Prop} (inv : Inv P) (below : Below old P (buyer t))
    (first : ∀ j, Below old P (218274722214861107602+319479999370622926848*j) → Q P (218274722214861107602+319479999370622926848*j))
    (second : ∀ j, Below old P (36451525551569269138+39934999921327865856*j) → Q P (36451525551569269138+39934999921327865856*j)) : Q P (buyer t) := by
  classical
  by_contra bad
  have ac : Active old (buyer t) := ⟨⟨by unfold buyer; omega,by unfold buyer; omega⟩,P,inv,below,bad⟩
  have on := Row314SignedSingleCarry.active_shield ac (unmarked t)
  rcases Row314Signed610Shield.support t on with ⟨j,eq⟩ | ⟨j,eq⟩
  · change buyer t=218274722214861107602+319479999370622926848*j at eq
    rw [eq] at below bad
    exact bad (first j below)
  · change buyer t=36451525551569269138+39934999921327865856*j at eq
    rw [eq] at below bad
    exact bad (second j below)
#print axioms unmarked
#print axioms active
#print axioms of_carries
end CollatzConjecture.Row314Signed610Guard
