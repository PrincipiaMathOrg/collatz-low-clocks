import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.HeavyLockOwnerAtlas
namespace CollatzConjecture.NativeUpperProfileData
open HeavyLockOwnerCover (Mask apart apart_sound clear_sound certified_hit)
open ThreeHeightSixGateCertificates (Form value Gate)

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
structure Row where
  f0 : ℕ
  f1 : ℕ
  g0 : ℕ
  g1 : ℕ
  u : ℕ
  v : ℕ
def rows : List Row:=[⟨3424690,3359232,92466514,90699264,3336,8192⟩,⟨567730,373248,183944530,120932352,835,2048⟩,⟨641458,373248,207832402,120932352,51,2048⟩,⟨1263538,1119744,3684476242,3265173504,1317,2048⟩,⟨1526194,1119744,405541387090,297538935552,6406,16384⟩,⟨1636786,1119744,4772867410,3265173504,634,2048⟩,⟨5682610,3359232,18641790802,11019960576,1526,16384⟩,⟨5991346,3359232,17470764370,9795520512,741,2048⟩,⟨6258610,3359232,369564657490,198359290368,6883,8192⟩,⟨31422898,30233088,45814581586,44079842304,805,4096⟩,⟨2056114,1119744,15176431954,8264970432,45616,65536⟩,⟨2143666,1119744,694547794,362797056,1263,2048⟩,⟨113164210,90699264,41248353106,33059881728,8038,16384⟩,⟨143397298,90699264,52268313682,33059881728,13499,16384⟩,⟨30971314,30233088,22578087250,22039921152,44,8192⟩,⟨31114162,30233088,11341110610,11019960576,1280,16384⟩,⟨40864690,30233088,13240159570,9795520512,1482,2048⟩,⟨50942386,30233088,16505333074,9795520512,799,2048⟩,⟨95271346,90699264,30867916114,29386561536,1881,2048⟩,⟨125504434,90699264,40663436626,29386561536,1198,2048⟩,⟨155737522,90699264,50458957138,29386561536,515,2048⟩,⟨165815218,90699264,4477010770,2448880128,1685,8192⟩,⟨180348850,90699264,65737154386,33059881728,5610,16384⟩]
def target : ℕ×ℕ:=(33594706,37748736)
abbrev Locked (b : ℕ):=b%target.2=target.1%target.2
def P0 (r : Row):=r.f0+r.f1*r.u
def P1 (r : Row):=r.f1*r.v
def owner : Mask:=(.fork 946 4608 (.fork 946 9216 (.fork 946 27648 (.fork 3429298 8957952 (.fork 13664306098 55037657088 (.leaf 509003219890 1486016741376) (.fork 233814934450 495338913792 (.leaf 1224492762034 1486016741376) (.leaf 729153848242 1486016741376))) (.leaf 24369058738 123834728448)) (.fork 802738 28311552 (.fork 3568058290 20639121408 (.leaf 24207179698 61917364224) (.leaf 44846301106 61917364224)) (.fork 57425842 84934656 (.leaf 1416380338 2293235712) (.leaf 312229810 764411904)))) (.fork 946 9216 (.leaf 38729466802 495338913792) (.fork 65458 147456 (.leaf 51080298418 73383542784) (.fork 802738 9437184 (.fork 46865858482 61917364224 (.leaf 108783222706 185752092672) (.fork 46865858482 61917364224 (.leaf 46865858482 185752092672) (.leaf 170700586930 185752092672))) (.leaf 19677106 764411904))))) (.fork 5554 9216 (.fork 5554 55296 (.fork 282034 663552 (.leaf 1361227186 247669456896) (.leaf 7174606258 18345885696)) (.fork 201946546 254803968 (.leaf 2495182258 6879707136) (.fork 711554482 764411904 (.leaf 711554482 2293235712) (.leaf 1475966386 2293235712)))) (.fork 5554 9216 (.leaf 23127852466 27518828544) (.fork 33202 36864 (.leaf 5131870642 55037657088) (.fork 111694258 113246208 (.leaf 152994075058 743008370688) (.leaf 11209822642 27518828544))))))
def valid (r : Row) := decide (0<target.2 ∧ r.u < r.v ∧ r.v=target.2/target.2.gcd r.g1 ∧ Locked (r.g0+r.g1*r.u)) && owner.covers (P0 r) (P1 r)
private theorem all_valid : rows.all valid=true :=by decide +kernel
def agrees (f g : Form) (r : Row):=decide (r.f0=f.constant ∧ r.f1=f.slope ∧ r.g0=g.constant ∧ r.g1=g.slope)
def check (f g : Form):=apart g.constant g.slope target.1 target.2 || rows.any (agrees f g)
theorem off {g : Form} (away : apart g.constant g.slope target.1 target.2=true) (u : ℕ) : ¬Locked (value g u) :=by
  intro phase
  have h : (value g u)%g.slope=g.constant%g.slope :=by simp [value,Nat.add_mod]
  rw [apart_sound h phase] at away
  contradiction
def C0 (r : Row):=r.g0+r.g1*r.u
def C1 (r : Row):=r.g1*r.v
theorem extract {f g : Form} {z : ℕ} (checked : check f g=true)
    (locked : Locked (value g z)) :
    ∃ r∈rows,∃ k,owner.hit (value f z)=true ∧ value f z=P0 r+P1 r*k ∧ value g z=C0 r+C1 r*k :=by
  rcases Bool.or_eq_true_iff.mp checked with away|inside
  · exact False.elim (off away z locked)
  obtain ⟨r,mem,good⟩:=List.any_eq_true.mp inside
  obtain ⟨aa,bb,cc,dd⟩:=of_decide_eq_true good
  obtain ⟨metaOk,cover⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_valid r mem)
  obtain ⟨pos,lim,period,start⟩:=of_decide_eq_true metaOk
  have hz : Nat.ModEq target.2 (r.g0+r.g1*z) target.1 :=by simpa [cc,dd,value,Locked,Nat.ModEq] using locked
  have hs : Nat.ModEq target.2 (r.g0+r.g1*r.u) target.1 :=start
  have cancel:=(hz.trans hs.symm).add_left_cancel' r.g0
  have x : z%r.v=r.u :=by rw [←Nat.mod_eq_of_lt lim,period];exact cancel.cancel_left_div_gcd pos
  have reb : z=r.u+r.v*(z/r.v) :=by rw [←x];exact (Nat.mod_add_div ..).symm
  have eq : value f z=P0 r+P1 r*(z/r.v) :=by
    unfold P0 P1 value;rw [←aa,←bb];nth_rewrite 1 [reb];ring
  refine ⟨r,mem,z/r.v,?_,eq,?_⟩
  · rw [eq];exact certified_hit owner cover _
  · unfold C0 C1 value;rw [←cc,←dd];nth_rewrite 1 [reb];ring
def modes : List (ℕ×ℕ):=[(14573261746,57982058496),(36950341042,28991029248),(47170811314,28991029248),(50910922162,38654705664),(85278160306,77309411328),(92769768370,57982058496),(196025565106,117546246144),(436132271026,309237645312)]
def buyers : List (ℕ×ℕ):=[(1713966178934098,6847565144260608),(2474806750518610,20542695432781824),(3262650918149458,4874877920083968),(3996487893687634,6847565144260608),(4448979991436626,6847565144260608),(6731501706190162,6847565144260608),(9716909339614546,164341563462254592),(15803633912290642,54780521154084864),(18904950851542354,20542695432781824),(52323981348347218,54780521154084864),(53478636174482770,184884258895036416),(62325636844264786,184884258895036416),(781346143773695314,1663958330055327744),(2690968141973986642,2958148142320582656)]
def digits : List (ℕ×ℕ):=[(123,1024),(256,1024),(296,1024),(345,1024),(480,1024),(484,8192),(597,1024),(665,1024),(942,1024),(1006,1024),(2363,8192),(7824,8192),(13173,19683),(14904,16384)]
def OwnerShape (b : ℕ) := ∃ f∈modes,b%f.2=f.1%f.2
def Covered (b : ℕ) := ∃ f∈buyers,∃ k,b=f.1+f.2*k
def cheapForm (a m : ℕ):=owner.clear a m || modes.any (fun f=>decide (m%f.2=0 ∧ a%f.2=f.1%f.2))
theorem physical_cheap {a m b t : ℕ} (ok : cheapForm a m=true) (h : owner.hit b=true) (eqn : b=a+m*t) : OwnerShape b :=by
  rcases Bool.or_eq_true_iff.mp ok with dis|yes
  · subst b
    have phase : (a+m*t)%m=a%m :=by simp [Nat.add_mod]
    rw [clear_sound owner h phase] at dis
    contradiction
  obtain ⟨f,mem,verified⟩:=List.any_eq_true.mp yes
  obtain ⟨flat,start⟩:=of_decide_eq_true verified
  refine ⟨f,mem,?_⟩
  rw [eqn,Nat.add_mod,Nat.mul_mod,flat,zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,start]

def handles (r : Row) (f : ℕ×ℕ) := apart (P0 r) (P1 r) f.1 f.2 || digits.any (fun u=>decide
  (0<f.2 ∧ u.1<u.2 ∧ u.2=f.2/f.2.gcd (P1 r) ∧ (P0 r+P1 r*u.1)%f.2=f.1%f.2 ∧
     (C0 r+C1 r*u.1,C1 r*u.2)∈buyers))
theorem census : rows.all (fun r=>modes.all (handles r))=true :=by decide +kernel
theorem project {r : Row} (mem : r∈rows) {k : ℕ} (shape : OwnerShape (P0 r+P1 r*k)) : Covered (C0 r+C1 r*k) :=by
  obtain ⟨f,good,meet⟩:=shape
  have checked:=List.all_eq_true.mp (List.all_eq_true.mp census r mem) f good
  rcases Bool.or_eq_true_iff.mp checked with off|yes
  · have parentPhase : (P0 r+P1 r*k)%P1 r=P0 r%P1 r :=by simp [Nat.add_mod]
    rw [apart_sound parentPhase meet] at off
    contradiction
  obtain ⟨u,_,ok⟩:=List.any_eq_true.mp yes
  obtain ⟨pos,small,period,base,trg⟩:=of_decide_eq_true ok
  have same : Nat.ModEq f.2 (P0 r+P1 r*k) (P0 r+P1 r*u.1) := meet.trans base.symm
  have eq : k%u.2=u.1 :=by
    rw [←Nat.mod_eq_of_lt small,period]
    exact (same.add_left_cancel' (P0 r)).cancel_left_div_gcd pos
  have reb : k=u.1+u.2*(k/u.2) :=by rw [←eq];exact (Nat.mod_add_div ..).symm
  refine ⟨_,trg,k/u.2,?_⟩
  change C0 r+C1 r*k=(C0 r+C1 r*u.1)+(C1 r*u.2)*(k/u.2)
  nth_rewrite 1 [reb];ring

theorem gate_result {f g : Form} {z : ℕ} (ok : check f g=true) (lock : Locked (value g z))
    (cheap : owner.hit (value f z)=true→OwnerShape (value f z)) : Covered (value g z) :=by
  obtain ⟨r,mem,k,hit,first,last⟩:=extract ok lock
  rw [last]
  apply project mem
  rw [←first];exact cheap hit
theorem count : buyers.length=14 :=by decide +kernel
#print axioms census
#print axioms gate_result
#print axioms count
end CollatzConjecture.NativeUpperProfileData
