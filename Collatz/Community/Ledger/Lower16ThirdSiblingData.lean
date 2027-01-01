import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.HeavyLockOwnerAtlas
namespace CollatzConjecture.Lower16ThirdSiblingData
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
def rows : List Row:=[⟨1526194,1119744,405541387090,297538935552,275573117849,2199023255552⟩,⟨5682610,3359232,18641790802,11019960576,401321096055,2199023255552⟩,⟨2056114,1119744,15176431954,8264970432,2623831928540,8796093022208⟩,⟨113164210,90699264,41248353106,33059881728,1301119020689,2199023255552⟩,⟨143397298,90699264,52268313682,33059881728,568111268838,2199023255552⟩,⟨31114162,30233088,11341110610,11019960576,2108879008385,2199023255552⟩,⟨180348850,90699264,65737154386,33059881728,1626900243733,2199023255552⟩]
def target : ℕ×ℕ:=(2193284489633362,5066549580791808)
abbrev Locked (b : ℕ):=b%target.2=target.1%target.2
def P0 (r : Row):=r.f0+r.f1*r.u
def P1 (r : Row):=r.f1*r.v
def owner : Mask:=(.fork 946 4608 (.fork 464717203445170 10133099161583616 (.leaf 63757924641887557042 66483263599150104576) (.fork 7205098221089396146 7387029288794456064 (.leaf 147558654708184061362 199449790797450313728) (.fork 51527273953856132530 66483263599150104576 (.leaf 51527273953856132530 199449790797450313728) (.leaf 118010537553006237106 199449790797450313728)))) (.fork 946 9216 (.leaf 1348130668148712370 7387029288794456064) (.fork 10162 18432 (.leaf 2938020058993149874 9849372385059274752) (.leaf 308571345274236850 2462343096264818688))))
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
def modes : List (ℕ×ℕ):=[(2541635506,1289945088)]
def buyers : List (ℕ×ℕ):=[(385183137036289010130514,654295038711035754184704)]
def digits : List (ℕ×ℕ):=[(5,9)]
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
theorem count : buyers.length=1 :=by decide +kernel
#print axioms census
#print axioms gate_result
#print axioms count
end CollatzConjecture.Lower16ThirdSiblingData
