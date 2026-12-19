import Collatz.Community.Ledger.OriginalH1WideData
import Collatz.Community.Ledger.HeavyLockOwnerAtlas
namespace CollatzConjecture.OriginalH1WideShieldTable
open HeavyLockOwnerCover (Mask apart apart_sound clear_sound certified_hit)
open ThreeHeightSixGateCertificates (Form value Gate)
open OriginalH1WideData (target)
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
structure Row where
  f0 : ℕ
  f1 : ℕ
  g0 : ℕ
  g1 : ℕ
  u : ℕ
  v : ℕ
  deriving DecidableEq
def rows : List Row:=[⟨1526194,1119744,80106942610,58773123072,378,2048⟩,⟨1899442,1119744,99697983634,58773123072,1743,2048⟩,⟨13184434,10077696,21625767442,16529940864,55239,65536⟩,⟨2056114,1119744,15176431954,8264970432,32863,131072⟩,⟨2166706,1119744,37908684946,19591041024,1211,2048⟩,⟨17350066,10077696,33728528530,19591041024,205,2048⟩,⟨34187698,30233088,6230707858,5509980288,32388,65536⟩,⟨150115762,90699264,492454744210,297538935552,17216,32768⟩]
abbrev Locked (b : ℕ):=b%target.2=target.1%target.2
def P0 (r : Row):=r.f0+r.f1*r.u
def P1 (r : Row):=r.f1*r.v
def owner : Mask:=(.fork 946 4608 (.fork 10162 13824 (.fork 51634 55296 (.leaf 1358176690 2293235712) (.leaf 36800203186 146767085568)) (.leaf 556695033778 660451885056)) (.fork 946 4608 (.fork 946 13824 (.fork 14770 27648 (.leaf 1561628644786 2972033482752) (.leaf 979223441842 1981355655168)) (.leaf 2083277746 20639121408)) (.fork 424789426 764411904 (.leaf 1953613234 2293235712) (.leaf 424789426 2293235712))))
def special : Row := ⟨13184434,10077696,21625767442,16529940864,55239,65536⟩
def cheapMod : ℕ:=19327352832
def cheapBase : ℕ:=28212729778
def shape (b : ℕ):=b%69331597085638656=68078103705866386
def valid (r : Row) := decide (0<target.2 ∧ r.u < r.v ∧ r.v=target.2/target.2.gcd r.g1 ∧ Locked (r.g0+r.g1*r.u)) && owner.covers (P0 r) (P1 r) && (apart (P0 r) (P1 r) cheapBase cheapMod || decide (r=special))
private theorem all_valid : rows.all valid=true :=by decide +kernel
def agrees (f g : Form) (r : Row):=decide (r.f0=f.constant ∧ r.f1=f.slope ∧ r.g0=g.constant ∧ r.g1=g.slope)
def check (f g : Form):=apart g.constant g.slope target.1 target.2 || rows.any (agrees f g)
theorem off {g : Form} (away : apart g.constant g.slope target.1 target.2=true) (u : ℕ) : ¬Locked (value g u) :=by
  intro phase
  have h : (value g u)%g.slope=g.constant%g.slope :=by simp [value,Nat.add_mod]
  rw [apart_sound h phase] at away
  contradiction
theorem gate_result {f g : Form} {z : ℕ} (checked : check f g=true)
    (locked : Locked (value g z)) (cheap : owner.hit (value f z)=true → (value f z)%cheapMod=cheapBase%cheapMod) : shape (value g z) :=by
  rcases Bool.or_eq_true_iff.mp checked with away|inside
  · exact False.elim (off away z locked)
  obtain ⟨r,mem,good⟩:=List.any_eq_true.mp inside
  obtain ⟨aa,bb,cc,dd⟩:=of_decide_eq_true good
  obtain ⟨checked,offOr⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_valid r mem)
  obtain ⟨metaOk,cover⟩:=Bool.and_eq_true_iff.mp checked
  obtain ⟨pos,lim,period,start⟩:=of_decide_eq_true metaOk
  have hz : Nat.ModEq target.2 (r.g0+r.g1*z) target.1 :=by simpa [cc,dd,value,Locked,Nat.ModEq] using locked
  have hs : Nat.ModEq target.2 (r.g0+r.g1*r.u) target.1 :=start
  have cancel:=(hz.trans hs.symm).add_left_cancel' r.g0
  have x : z%r.v=r.u :=by rw [←Nat.mod_eq_of_lt lim,period];exact cancel.cancel_left_div_gcd pos
  have reb : z=r.u+r.v*(z/r.v) :=by rw [←x];exact (Nat.mod_add_div ..).symm
  have eq : value f z=P0 r+P1 r*(z/r.v) :=by
    unfold P0 P1 value;rw [←aa,←bb];nth_rewrite 1 [reb];ring
  have gateEq : value g z=(r.g0+r.g1*r.u)+(r.g1*r.v)*(z/r.v) :=by
    unfold value;rw [←cc,←dd];nth_rewrite 1 [reb];ring
  have priced:=cheap (eq ▸ certified_hit owner cover _)
  rw [eq] at priced
  rcases Bool.or_eq_true_iff.mp offOr with off|specialHit
  · have h : (P0 r+P1 r*(z/r.v))%P1 r=P0 r%P1 r :=by simp [Nat.add_mod]
    rw [apart_sound h priced] at off
    contradiction
  · have e:=of_decide_eq_true specialHit
    subst r
    let k:=z/special.v
    change (556695033778+660451885056*k)%19327352832=28212729778%19327352832 at priced
    rw [gateEq];change (913119029153938+1083306204463104*k)%69331597085638656=68078103705866386
    omega
def cheapForm (a m : ℕ):=owner.clear a m || decide (m%cheapMod=0 ∧ a%cheapMod=cheapBase%cheapMod)
theorem physical_cheap {a m b t : ℕ} (ok : cheapForm a m=true) (h : owner.hit b=true) (eqn : b=a+m*t) : b%cheapMod=cheapBase%cheapMod :=by
  rcases Bool.or_eq_true_iff.mp ok with clear|matched
  · subst b
    have phase : (a+m*t)%m=a%m :=by simp [Nat.add_mod]
    exact False.elim (Bool.noConfusion ((clear_sound owner h phase).symm.trans clear))
  · obtain ⟨dz,addr⟩:=of_decide_eq_true matched
    rw [eqn,Nat.add_mod,Nat.mul_mod,dz,zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,addr]
#print axioms gate_result
end CollatzConjecture.OriginalH1WideShieldTable
