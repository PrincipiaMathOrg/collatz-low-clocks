import Collatz.Community.Ledger.WalletChartNaturalPrice
namespace CollatzConjecture.WalletChartSurplus
open WalletPositiveFareFloor (Path)
open WalletChartNaturalPorts (slope owner intercept)
open WalletChartNaturalPrice (start D W)
open WalletCriticalSampleCheck (Row A S axis)
open WalletLadderWords (C)
def chosen : Row→Bool | .r29=>false | _=>true
def factor (arm:Bool):ℕ:=if arm then 3^25 else 3^19
def Strict (z:Row) (side arm:Bool) (j h g:ℕ):Prop:=
  2^g*D*slope z side*2^j < W*S z*factor arm*3^h
theorem plain {j h x y} (p:Path j h x y):(3:ℤ)^h*(x-1)≤2^j*(y-1):=by
  induction p with
  | nil=>simp
  | @odd j h x y z p eq ih=>
    rw [pow_succ,pow_succ]
    have q:=mul_le_mul_of_nonneg_left ih (by decide:0≤(3:ℤ))
    have pos:0≤(2:ℤ)^j:=by positivity
    linear_combination q-2^j*eq+pos
  | @even j h x y z p eq ih=>
    rw [pow_succ]
    linear_combination ih-2^j*eq
theorem raw (arm:Bool) (u:ℕ):factor arm*(2*C u+1) ≤ 2*D*start arm u:=by
  cases arm <;> unfold factor start D C <;> simp <;> omega
theorem fee_bound {z side arm j h g u R}
    (p:Path j h ((start arm u:ℤ)+1) ((owner z side R:ℤ)+1))
    (fit:Strict z side arm j h g):
    2^g*(2*C u+1)*slope z side < 2*W*S z*(owner z side R):=by
  have scalar:=plain p
  simp only [add_sub_cancel_right] at scalar
  have aff:3^h*start arm u≤2^j*owner z side R:=by exact_mod_cast scalar
  have big:0<owner z side R:=by cases z <;> cases side <;> unfold owner intercept <;> positivity
  have pos:0<2*owner z side R:=by positivity
  have tmp:(factor arm*3^h)*(2^g*(2*C u+1)*slope z side)<
      (factor arm*3^h)*(2*W*S z*(owner z side R)):=by
    calc
      _=(3^h*2^g*slope z side)*(factor arm*(2*C u+1)):=by ring
      _≤(3^h*2^g*slope z side)*(2*D*start arm u):=Nat.mul_le_mul_left _ (raw arm u)
      _=(2*D*2^g*slope z side)*(3^h*start arm u):=by ring
      _≤(2*D*2^g*slope z side)*(2^j*owner z side R):=Nat.mul_le_mul_left _ aff
      _=(2^g*D*slope z side*2^j)*(2*owner z side R):=by ring
      _<(W*S z*factor arm*3^h)*(2*owner z side R):=Nat.mul_lt_mul_of_pos_right fit pos
      _=_:=by ring
  exact Nat.lt_of_mul_lt_mul_left tmp
def excess (z:Row):ℕ:=2*W*(S z*intercept z (chosen z)-A z*slope z (chosen z))
def unit (z:Row) (g:ℕ):ℕ:=Nat.gcd (2^g*D) (W*S z)
theorem fault {z arm j h g u R d}
    (p:Path j h ((start arm u:ℤ)+1) ((owner z (chosen z) R:ℤ)+1))
    (fit:Strict z (chosen z) arm j h g)
    (eq:2^g*C u=W*axis z R+d):
    g<42 ∧ (2*d+2^g)*slope z (chosen z)<excess z ∧ (W*A z+d)%unit z g=(2^g*170422476850)%unit z g:=by
  have lim:=fee_bound p fit
  have base:A z*slope z (chosen z)≤S z*intercept z (chosen z):=by cases z <;> decide +kernel
  have ex:excess z+2*W*(A z*slope z (chosen z))=2*W*(S z*intercept z (chosen z)):=by
    unfold excess;rw [←Nat.mul_add,Nat.sub_add_cancel base]
  have cost:(2*d+2^g)*slope z (chosen z)<excess z:=by
    unfold axis at eq
    unfold owner at lim
    linear_combination lim-2*slope z (chosen z)*eq-ex
  have big:excess z≤2^42*slope z (chosen z):=by cases z <;> decide +kernel
  have small:g<42:=by
    by_contra! no
    have far:2^42≤(2:ℕ)^g:=Nat.pow_le_pow_right (by decide) no
    nlinarith only [cost,big,Nat.mul_le_mul_right (slope z (chosen z)) far]
  have m:unit z g∣2^g*D:=Nat.gcd_dvd_left _ _
  have s:unit z g∣W*S z:=Nat.gcd_dvd_right _ _
  have sc:2^g*170422476850+(2^g*D)*u=(W*A z+d)+(W*S z)*R:=by
    unfold axis C at eq
    unfold D;linear_combination eq
  have die1:unit z g∣(2^g*D)*u:=dvd_mul_of_dvd_left m _
  have die2:unit z g∣(W*S z)*R:=dvd_mul_of_dvd_left s _
  obtain ⟨i,hi⟩:=die1
  obtain ⟨v,hv⟩:=die2
  rw [hi,hv] at sc
  refine ⟨small,cost,?_⟩
  calc
    _=((W*A z+d)+unit z g*v)%unit z g:=(Nat.add_mul_mod_self_left ..).symm
    _=(2^g*170422476850+unit z g*i)%unit z g:=congrArg (fun n=>n%unit z g) sc.symm
    _=_:=Nat.add_mul_mod_self_left ..
#print axioms fault
end CollatzConjecture.WalletChartSurplus
