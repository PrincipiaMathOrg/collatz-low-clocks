import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.HeavyLockOwnerAtlas
namespace CollatzConjecture.Lower16Sibling1Data
open HeavyLockOwnerCover (Mask apart apart_sound clear_sound certified_hit)
open ThreeHeightSixGateCertificates (Form value Gate)
def target : ℕ×ℕ:=(274160561204242,633318697598976)
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
structure Row where
  f0 : ℕ
  f1 : ℕ
  g0 : ℕ
  g1 : ℕ
  u : ℕ
  v : ℕ
def rows : List Row:=[⟨1775026,1119744,3881981458,2448880128,23912231107,137438953472⟩,⟨1913266,1119744,464923666,272097792,107188913984,137438953472⟩,⟨13184434,10077696,21625767442,16529940864,266803234500,549755813888⟩,⟨2056114,1119744,15176431954,8264970432,698960404057,1099511627776⟩,⟨34187698,30233088,6230707858,5509980288,323029027707,549755813888⟩]
abbrev Locked (b : ℕ):=b%target.2=target.1%target.2
def P0 (r : Row):=r.f0+r.f1*r.u
def P1 (r : Row):=r.f1*r.v
def owner : Mask:=(.fork 946 4608 (.fork 5554 9216 (.fork 411058 442368 (.leaf 782656718682457522 1231171548132409344) (.leaf 2688761889120896434 5540271966595842048)) (.leaf 120024143302013362 153896443516551168)) (.fork 10162 18432 (.leaf 9766165021254356914 16620815899787526144) (.leaf 26775577310451634 153896443516551168)))
def valid (r : Row) := decide (0<target.2 ∧ r.u < r.v ∧ r.v=target.2/target.2.gcd r.g1 ∧ Locked (r.g0+r.g1*r.u)) && owner.covers (P0 r) (P1 r)
private theorem all_valid : rows.all valid=true :=by decide +kernel
def agrees (f g : Form) (r : Row):=decide (r.f0=f.constant ∧ r.f1=f.slope ∧ r.g0=g.constant ∧ r.g1=g.slope)
def check (f g : Form):=apart g.constant g.slope target.1 target.2 || rows.any (agrees f g)
theorem off {g : Form} (away : apart g.constant g.slope target.1 target.2=true) (u : ℕ) : ¬Locked (value g u) :=by
  intro phase
  have h : (value g u)%g.slope=g.constant%g.slope :=by simp [value,Nat.add_mod]
  rw [apart_sound h phase] at away
  contradiction
theorem gate_result {f g : Form} {z : ℕ} (checked : check f g=true)
    (locked : Locked (value g z)) : owner.hit (value f z)=true :=by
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
  rw [eq]; exact certified_hit owner cover _
def cheapForm (a m : ℕ):=owner.clear a m
theorem physical_cheap {a m b t : ℕ} (ok : cheapForm a m=true) (h : owner.hit b=true) (eqn : b=a+m*t) : False :=by
  subst b
  have phase : (a+m*t)%m=a%m :=by simp [Nat.add_mod]
  exact Bool.noConfusion ((clear_sound owner h phase).symm.trans ok)
#print axioms gate_result
end CollatzConjecture.Lower16Sibling1Data
