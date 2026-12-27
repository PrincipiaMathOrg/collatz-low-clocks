import Collatz.Community.Ledger.HeavyLockOwnerAtlas
import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.HeavyLockShieldTable
open HeavyLockOwnerCover (Mask apart apart_sound clear_sound certified_hit)
open ThreeHeightSixGateCertificates (Form value Gate)
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000
structure Row where
  side : Bool
  f0 : ℕ
  f1 : ℕ
  g0 : ℕ
  g1 : ℕ
  u : ℕ
  v : ℕ
  deriving DecidableEq
def rows : List Row := [⟨false,1526194,1119744,405541387090,297538935552,12107,32768⟩,⟨false,5682610,3359232,18641790802,11019960576,24381,32768⟩,⟨false,2056114,1119744,15176431954,8264970432,119780,131072⟩,⟨false,113164210,90699264,41248353106,33059881728,10195,32768⟩,⟨false,143397298,90699264,52268313682,33059881728,32040,32768⟩,⟨false,31114162,30233088,11341110610,11019960576,24135,32768⟩,⟨false,180348850,90699264,65737154386,33059881728,7767,32768⟩,⟨true,3424690,3359232,92466514,90699264,1576200,4194304⟩,⟨true,567730,373248,183944530,120932352,447299,1048576⟩,⟨true,641458,373248,207832402,120932352,149555,1048576⟩,⟨true,1263538,1119744,3684476242,3265173504,609573,1048576⟩,⟨true,1526194,1119744,405541387090,297538935552,4364550,8388608⟩,⟨true,1636786,1119744,4772867410,3265173504,959098,1048576⟩,⟨true,5682610,3359232,18641790802,11019960576,5113334,8388608⟩,⟨true,5991346,3359232,17470764370,9795520512,47845,1048576⟩,⟨true,6258610,3359232,369564657490,198359290368,2038499,4194304⟩,⟨true,31422898,30233088,45814581586,44079842304,164645,2097152⟩,⟨true,2056114,1119744,15176431954,8264970432,2929200,33554432⟩,⟨true,2143666,1119744,694547794,362797056,343279,1048576⟩,⟨true,113164210,90699264,41248353106,33059881728,2318182,8388608⟩,⟨true,143397298,90699264,52268313682,33059881728,7910587,8388608⟩,⟨true,30971314,30233088,22578087250,22039921152,3031084,4194304⟩,⟨true,31114162,30233088,11341110610,11019960576,3147008,8388608⟩,⟨true,40864690,30233088,13240159570,9795520512,351690,1048576⟩,⟨true,50942386,30233088,16505333074,9795520512,701215,1048576⟩,⟨true,95271346,90699264,30867916114,29386561536,626521,1048576⟩,⟨true,125504434,90699264,40663436626,29386561536,976046,1048576⟩,⟨true,155737522,90699264,50458957138,29386561536,276995,1048576⟩,⟨true,165815218,90699264,4477010770,2448880128,3901077,4194304⟩,⟨true,180348850,90699264,65737154386,33059881728,3560938,8388608⟩]
def modn : Bool → ℕ | false=>75497472 | true=>19327352832
def addr : Bool → ℕ | false=>42771538 | true=>15170837842
abbrev Locked (s : Bool) (b : ℕ) := b%modn s=addr s%modn s
def P0 (r : Row) := r.f0+r.f1*r.u
def P1 (r : Row) := r.f1*r.v
def C0 (r : Row) := r.g0+r.g1*r.u
def C1 (r : Row) := r.g1*r.v
def owner : Mask := (.fork 946 4608 (.fork 5554 9216 (.fork 5554 18432 (.fork 282034 663552 (.leaf 91639060278706 126806761930752) (.leaf 4887180201394 9393093476352)) (.fork 5554 36864 (.leaf 6847797331378 14089640214528) (.fork 30268814770 130459631616 (.leaf 160728446386 3522410053632) (.fork 291188078002 391378894848 (.leaf 1073945867698 1174136684544) (.leaf 682566972850 1174136684544))))) (.fork 33202 36864 (.fork 106930 110592 (.fork 18457579954 57982058496 (.leaf 353824978522546 380420285792256) (.leaf 5294824903090 14089640214528)) (.leaf 729706693042 990677827584)) (.fork 180658 221184 (.leaf 17176880882098 28179280429056) (.fork 44189647282 110075314176 (.leaf 704641532338 2972033482752) (.fork 924792160690 990677827584 (.leaf 2906147815858 2972033482752) (.leaf 924792160690 2972033482752)))))) (.fork 946 9216 (.fork 946 27648 (.fork 3429298 8957952 (.fork 13002551378866 28179280429056 (.leaf 322974636098482 760840571584512) (.fork 210257514382258 253613523861504 (.leaf 717484562105266 760840571584512) (.leaf 210257514382258 760840571584512))) (.leaf 4977758196658 63403380965376)) (.fork 28594 110592 (.fork 36494393266 43486543872 (.leaf 384386744242 1174136684544) (.leaf 166954024882 391378894848)) (.fork 28594 110592 (.fork 65485422514 10567230160896 (.leaf 21199945744306 31701690482688) (.leaf 10632715583410 31701690482688)) (.leaf 81907118002 110075314176)))) (.fork 946 9216 (.fork 10162 18432 (.fork 65458 147456 (.leaf 3279956180914 37572373905408) (.fork 2671525810 4831838208 (.fork 25123398369202 31701690482688 (.leaf 88526779334578 95105071448064) (.fork 25123398369202 31701690482688 (.leaf 25123398369202 95105071448064) (.leaf 56825088851890 95105071448064))) (.leaf 55821746098 391378894848))) (.leaf 134124992434 146767085568)) (.fork 946 18432 (.leaf 95143800914866 253613523861504) (.leaf 13558266802 36691771392)))))
def cheapMod := 117546246144
def cheapBase := 196025565106
def shape (b : ℕ) := b%(576*66119763456)=82+576*44144616916
def result (side : Bool) (b : ℕ) := side=true ∧ shape b
def special : Row := ⟨true,567730,373248,183944530,120932352,447299,1048576⟩
def valid (r : Row) := decide (0 < modn r.side ∧ r.u < r.v ∧ r.v=modn r.side/(modn r.side).gcd r.g1 ∧
    Locked r.side (r.g0+r.g1*r.u)) && owner.covers (P0 r) (P1 r) &&
    (apart (P0 r) (P1 r) cheapBase cheapMod || decide (r=special))
private theorem all_valid : rows.all valid=true := by decide +kernel
def agrees (s : Bool) (f g : Form) (r : Row) := decide
  (r.side=s ∧ r.f0=f.constant ∧ r.f1=f.slope ∧ r.g0=g.constant ∧ r.g1=g.slope)
def check (s : Bool) (f g : Form) :=
  apart g.constant g.slope (addr s) (modn s) || rows.any (agrees s f g)
theorem disjoint_locked {s : Bool} {g : Form} (away : apart g.constant g.slope (addr s) (modn s)=true) (z : ℕ) :
    ¬Locked s (value g z) := by
  intro phase
  have h : (value g z)%g.slope=g.constant%g.slope := by simp [value,Nat.add_mod]
  rw [apart_sound h phase] at away
  contradiction
theorem extract {side : Bool} {f g : Form} {z : ℕ} (checked : check side f g=true)
    (locked : Locked side (value g z)) :
    ∃ r∈rows, ∃ k, r.side=side ∧ value f z=P0 r+P1 r*k ∧ value g z=C0 r+C1 r*k := by
  rcases Bool.or_eq_true_iff.mp checked with away|inside
  · exact False.elim (disjoint_locked away z locked)
  obtain ⟨r,mem,matchok⟩:=List.any_eq_true.mp inside
  obtain ⟨same,aa,bb,cc,dd⟩:=of_decide_eq_true matchok
  obtain ⟨vcheck,_⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_valid r mem)
  obtain ⟨metaOk,_⟩:=Bool.and_eq_true_iff.mp vcheck
  obtain ⟨pos,lim,period,start⟩:=of_decide_eq_true metaOk
  have hz : Nat.ModEq (modn r.side) (r.g0+r.g1*z) (addr r.side) := by simpa [same,cc,dd,value,Locked,Nat.ModEq] using locked
  have hs : Nat.ModEq (modn r.side) (r.g0+r.g1*r.u) (addr r.side) := start
  have cancel:=(hz.trans hs.symm).add_left_cancel' r.g0
  have x : z%r.v=r.u := by
    rw [←Nat.mod_eq_of_lt lim,period]
    exact cancel.cancel_left_div_gcd pos
  have rebase : z=r.u+r.v*(z/r.v) := by rw [←x];exact (Nat.mod_add_div ..).symm
  refine ⟨r,mem,z/r.v,same,?_,?_⟩
  · unfold P0 P1 value
    rw [←aa,←bb]
    calc r.f0+r.f1*z = r.f0+r.f1*(r.u+r.v*(z/r.v)) := congrArg (fun k=>r.f0+r.f1*k) rebase
         _ = _ := by ring
  · unfold C0 C1 value
    rw [←cc,←dd]
    calc r.g0+r.g1*z = r.g0+r.g1*(r.u+r.v*(z/r.v)) := congrArg (fun k=>r.g0+r.g1*k) rebase
         _ = _ := by ring
def cheapForm (a m : ℕ) := owner.clear a m || decide (m%cheapMod=0 ∧ a%cheapMod=cheapBase%cheapMod)
theorem physical_cheap {a m b t : ℕ} (ok : cheapForm a m=true) (h : owner.hit b=true) (eqn : b=a+m*t) :
    b%cheapMod=cheapBase%cheapMod := by
  rcases Bool.or_eq_true_iff.mp ok with dis|yes
  · subst b
    have partialEq : (a+m*t)%m=a%m := by simp [Nat.add_mod]
    rw [clear_sound owner h partialEq] at dis
    contradiction
  · obtain ⟨flat,start⟩:=of_decide_eq_true yes
    rw [eqn,Nat.add_mod,Nat.mul_mod,flat,zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,start]
theorem gate_result {side : Bool} {f g : Form} {z : ℕ} (checked : check side f g=true)
    (locked : Locked side (value g z))
    (cheap : owner.hit (value f z)=true → (value f z)%cheapMod=cheapBase%cheapMod) :
    result side (value g z) := by
  obtain ⟨r,mem,k,sideEq,pa,child⟩:=extract checked locked
  obtain ⟨left,off⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_valid r mem)
  obtain ⟨_,cover⟩:=Bool.and_eq_true_iff.mp left
  have cost:=cheap (pa ▸ certified_hit owner cover k)
  rw [pa] at cost
  rcases Bool.or_eq_true_iff.mp off with reject|one
  · have hz : (P0 r+P1 r*k)%P1 r=P0 r%P1 r := by simp [Nat.add_mod]
    rw [apart_sound hz cost] at reject
    contradiction
  · have rs:=of_decide_eq_true one
    subst r
    rw [←sideEq,child]
    refine ⟨rfl,?_⟩
    change (166954024882+391378894848*k )%117546246144=196025565106%117546246144 at cost
    change (54093104061778+126806761930752*k)%(576*66119763456)=82+576*44144616916
    omega
#print axioms gate_result
end CollatzConjecture.HeavyLockShieldTable
namespace CollatzConjecture.HeavyLockShieldCatalog
open HeavyLockShieldTable ThreeHeightSixGateCertificates
open HeavyLockOwnerCover (apart)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
set_option maxRecDepth 45000
set_option maxHeartbeats 120000000
def cheapTickets (rs : List Row314FootOne.Ticket) := rs.all (fun r=>cheapForm r.gate.form.constant r.gate.form.slope)
def cheapInputs (gs : List Gate) := gs.all (fun g=>cheapForm g.form.constant g.form.slope)
theorem sixDonor {b : ℕ} (src : Row314TwoFamilyIndependentOne.SixDonor b) (h : owner.hit b=true) :
    b%cheapMod=cheapBase%cheapMod := by
  obtain ⟨_,rs,tag,r,mem,t,eqn⟩:=src
  have cert : cheapTickets rs=true := by cases tag <;> decide +kernel
  exact physical_cheap (List.all_eq_true.mp cert r mem) h eqn
theorem sixEdge {b c : ℕ} (src : Row314CarrySix.Edge b c) (h : owner.hit c=true) :
    c%cheapMod=cheapBase%cheapMod := by
  obtain ⟨f,gs,tag,g,mem,t,_,eqn⟩:=src
  have cert : cheapInputs gs=true := by cases tag <;> decide +kernel
  exact physical_cheap (List.all_eq_true.mp cert g mem) h eqn
theorem sixImage {b : ℕ} (src : Row314TwoFamilyLower.SixImages b) (h : owner.hit b=true) :
    b%cheapMod=cheapBase%cheapMod := by
  cases src with
  | ray0 t _ => exact physical_cheap (a:=123919282) (m:=63700992) (t:=t) (by decide +kernel) h rfl
  | ray1 t _ => exact physical_cheap (a:=146867122) (m:=75497472) (t:=t) (by decide +kernel) h rfl
  | ray2 t _ => exact physical_cheap (a:=363106738) (m:=339738624) (t:=t) (by decide +kernel) h rfl
  | ray3 t _ => exact physical_cheap (a:=610846642) (m:=362797056) (t:=t) (by decide +kernel) h rfl
  | ray4 t _ => exact physical_cheap (a:=1601921458) (m:=1207959552) (t:=t) (by decide +kernel) h rfl
  | ray5 t _ => exact physical_cheap (a:=2316852658) (m:=1811939328) (t:=t) (by decide +kernel) h rfl
  | ray6 t _ => exact physical_cheap (a:=3604323250) (m:=2717908992) (t:=t) (by decide +kernel) h rfl
  | ray7 t _ => exact physical_cheap (a:=3672876466) (m:=2717908992) (t:=t) (by decide +kernel) h rfl
  | ray8 t _ => exact physical_cheap (a:=4593941938) (m:=3623878656) (t:=t) (by decide +kernel) h rfl
  | ray9 t _ => exact physical_cheap (a:=6107508658) (m:=3057647616) (t:=t) (by decide +kernel) h rfl
  | ray10 t _ => exact physical_cheap (a:=6436764082) (m:=4831838208) (t:=t) (by decide +kernel) h rfl
  | ray11 t _ => exact physical_cheap (a:=7422300082) (m:=5804752896) (t:=t) (by decide +kernel) h rfl
  | ray12 t _ => exact physical_cheap (a:=10042519474) (m:=6879707136) (t:=t) (by decide +kernel) h rfl
  | ray13 t _ => exact physical_cheap (a:=14119604146) (m:=9663676416) (t:=t) (by decide +kernel) h rfl
theorem cheap {b : ℕ} (src : CheapSix b) (h : owner.hit b=true) : b%cheapMod=cheapBase%cheapMod := by
  rcases src with ticket|⟨_,a,edge⟩|image
  · exact sixDonor ticket h
  · exact sixEdge edge h
  · exact sixImage image h
def registered (f : Form) (gs : List Gate) := gs.all (fun g=>check false f g.form && check true f g.form)
theorem edge {s : Bool} {b c : ℕ} (src : Row314CarrySix.Edge b c) (budget : CheapSix b) (h : Locked s c) :
    result s c := by
  obtain ⟨f,gs,tag,g,mem,t,rfl,rfl⟩:=src
  have cert : registered f gs=true := by cases tag <;> decide +kernel
  have pair:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp cert g mem)
  have actual : check s f g.form=true := by cases s; exact pair.1;exact pair.2
  exact gate_result actual h (cheap budget)
def outside (a d : ℕ) := apart a d (addr false) (modn false) && apart a d (addr true) (modn true)
theorem off {side : Bool} {g : Form} (good : outside g.constant g.slope=true) (u : ℕ) : ¬ Locked side (value g u) := by
  have pair:=Bool.and_eq_true_iff.mp good
  cases side
  · exact disjoint_locked pair.1 u
  · exact disjoint_locked pair.2 u
def transitions (rs : List Row314FootInterior.Receipt) := rs.all (fun r=>outside r.gate.form.constant r.gate.form.slope)
theorem noTransition {s : Bool} {a b : ℕ} (src : Row314ConditionalInterior.Transition a b) : ¬Locked s b := by
  obtain ⟨_,f,rs,tag,r,mem,t,_,rfl⟩:=src
  have cert : transitions rs=true := by cases tag <;> decide +kernel
  exact off (List.all_eq_true.mp cert r mem) t
theorem noDirect {s : Bool} {b : ℕ} (src : Row314RepriceLower.DirectImages b) : ¬Locked s b := by
  cases src with
  | ray0 t => exact off (g:=⟨169400530,143327232⟩) (by decide +kernel) t
  | ray1 t => exact off (g:=⟨217176274,143327232⟩) (by decide +kernel) t
  | ray2 t => exact off (g:=⟨301156498,254803968⟩) (by decide +kernel) t
  | ray3 t => exact off (g:=⟨386091154,254803968⟩) (by decide +kernel) t
  | ray4 t => exact off (g:=⟨5086988434,4831838208⟩) (by decide +kernel) t
  | ray5 t => exact off (g:=⟨5144340754,2579890176⟩) (by decide +kernel) t
  | ray6 t => exact off (g:=⟨23149533394,11609505792⟩) (by decide +kernel) t
  | ray7 t => exact off (g:=⟨41154726034,20639121408⟩) (by decide +kernel) t
  | ray8 t => exact off (g:=⟨94931992018,77309411328⟩) (by decide +kernel) t
  | ray9 t => exact off (g:=⟨136744552594,77309411328⟩) (by decide +kernel) t
  | ray10 t => exact off (g:=⟨154156157074,77309411328⟩) (by decide +kernel) t
  | ray11 t => exact off (g:=⟨161728380370,154618822656⟩) (by decide +kernel) t
  | ray12 t => exact off (g:=⟨173067324562,97844723712⟩) (by decide +kernel) t
  | ray13 t => exact off (g:=⟨200822465746,173946175488⟩) (by decide +kernel) t
  | ray14 t => exact off (g:=⟨280554874066,173946175488⟩) (by decide +kernel) t
  | ray15 t => exact off (g:=⟨357017716882,309237645312⟩) (by decide +kernel) t
  | ray16 t => exact off (g:=⟨498764220562,309237645312⟩) (by decide +kernel) t
  | ray17 t => exact off (g:=⟨1112012375698,660451885056⟩) (by decide +kernel) t
  | ray18 t => exact off (g:=⟨1387729143442,1174136684544⟩) (by decide +kernel) t
  | ray19 t => exact off (g:=⟨1451960903314,1391569403904⟩) (by decide +kernel) t
  | ray20 t => exact off (g:=⟨1471344879250,1391569403904⟩) (by decide +kernel) t
  | ray21 t => exact off (g:=⟨1625963701906,1391569403904⟩) (by decide +kernel) t
  | ray22 t => exact off (g:=⟨1761198548626,1391569403904⟩) (by decide +kernel) t
  | ray23 t => exact off (g:=⟨1779108038290,1174136684544⟩) (by decide +kernel) t
  | ray24 t => exact off (g:=⟨1779342873490,1391569403904⟩) (by decide +kernel) t
  | ray25 t => exact off (g:=⟨2089820169874,1391569403904⟩) (by decide +kernel) t
  | ray26 t => exact off (g:=⟨2225055016594,1391569403904⟩) (by decide +kernel) t
  | ray27 t => exact off (g:=⟨2379673839250,1391569403904⟩) (by decide +kernel) t
  | ray28 t => exact off (g:=⟨2399057815186,1391569403904⟩) (by decide +kernel) t
  | ray29 t => exact off (g:=⟨5004055690642,2972033482752⟩) (by decide +kernel) t
  | ray30 t => exact off (g:=⟨6005282197906,4696546738176⟩) (by decide +kernel) t
  | ray31 t => exact off (g:=⟨6244781145490,5283615080448⟩) (by decide +kernel) t
  | ray32 t => exact off (g:=⟨6728384849554,4174708211712⟩) (by decide +kernel) t
  | ray33 t => exact off (g:=⟨7346860140178,4174708211712⟩) (by decide +kernel) t
  | ray34 t => exact off (g:=⟨7482094986898,4174708211712⟩) (by decide +kernel) t
  | ray35 t => exact off (g:=⟨8005986172306,5283615080448⟩) (by decide +kernel) t
  | ray36 t => exact off (g:=⟨8100570277522,4174708211712⟩) (by decide +kernel) t
  | ray37 t => exact off (g:=⟨8896099005586,5283615080448⟩) (by decide +kernel) t
  | ray38 t => exact off (g:=⟨11101833147538,9393093476352⟩) (by decide +kernel) t
  | ray39 t => exact off (g:=⟨14232864306322,9393093476352⟩) (by decide +kernel) t
  | ray40 t => exact off (g:=⟨27023769890578,21134460321792⟩) (by decide +kernel) t
  | ray41 t => exact off (g:=⟨189640977565330,95105071448064⟩) (by decide +kernel) t
  | ray42 t => exact off (g:=⟨853384399043986,427972821516288⟩) (by decide +kernel) t
  | ray43 t => exact off (g:=⟨1517127820522642,760840571584512⟩) (by decide +kernel) t
theorem shield {s : Bool} {b : ℕ} (src : Shield b) (h : Locked s b) : result s b := by
  cases src with
  | seed _ menu =>
    rcases menu with direct|⟨a,eligible,paid⟩
    · exact False.elim (noDirect direct h)
    · exact edge paid eligible h
  | next _ step => exact False.elim (noTransition step h)
#print axioms cheap
#print axioms edge
#print axioms shield
end CollatzConjecture.HeavyLockShieldCatalog
