import Collatz.Community.Ledger.WalletPumpedContacts
namespace CollatzConjecture.WalletNestedSeed
open WalletCriticalSampleCheck (Row A S axis)
open WalletPumpedContacts (clock value)
open WalletLadderWords (C up)
local notation "T" => shortcutStep
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def n (t:ℕ):ℕ:=(2^149-6716)+2^149*t
def donor (t:ℕ):ℕ:=C (n t)
theorem low (t:ℕ):T^[169] (donor t)=3^89*(t+1)-1:=by
  have form:donor t=C (2^149-6716)+2^169*(3^10*t):=by unfold donor n C;ring
  rw [form,WalletDifferentSeeds.lift (z:=3^89-1) (by decide +kernel) (o:=79) (by decide +kernel)]
  omega
theorem high (t:ℕ):T^[169] (up (donor t))=3^86*(t+1)-1:=by
  have form:donor t=C (2^149-6716)+2^169*(3^10*t):=by unfold donor n C;ring
  rw [form,WalletDifferentSeeds.up_add _ _ (by unfold C;omega),
    show 9*(2^169*(3^10*t))=2^169*(3^12*t) by ring,
    WalletDifferentSeeds.lift (z:=3^86-1) (by decide +kernel) (o:=74) (by decide +kernel)]
  omega
def suffix:Row→ℕ | .r29=>54 | .r40=>45 | .k24=>54
def gain:Row→ℕ | .r29=>3 | .r40=>3 | .k24=>5
def w:Row→Bool→ℕ
  | .r29,false=>818939778184354922 | .r29,true=>30331102895716848
  | .r40,false=>1214698068285326 | .r40,true=>44988817343900
  | .k24,false=>2189752278160494392 | .k24,true=>81101936228166458
def stride (z:Row) (b:Bool):ℕ:=2^(suffix z)*3^(gain z-(if b then 3 else 0))
def target (z:Row) (b:Bool) (R:ℕ):ℕ:=w z b+stride z b*R
theorem exit_arm (z:Row) (b:Bool) (R:ℕ):
    T^[suffix z] (target z b R)=T^[clock z] (value b (axis z R)):=by
  let o:=value b (A z)
  let s:ℕ:=(if b then 9 else 1)*S z
  have shape:value b (axis z R)=o+s*R:=by
    have pos:0<A z:=by cases z <;> decide
    cases b <;> simp [value,axis,o,s,WalletDifferentSeeds.up_add _ _ pos,Nat.mul_assoc]
  rw [shape]
  apply WalletGateSheet.equal_on_ray
  · exact dvd_mul_right _ _
  · cases z <;> cases b <;> decide
  · cases z <;> cases b <;> decide +kernel
  · cases z <;> cases b <;> decide +kernel
theorem ratio (z:Row) (R:ℕ):target z false R+1=27*(target z true R+1):=by
  cases z <;> simp [target,w,stride,suffix,gain] <;> ring
def Ball (z:Row) (m R:ℕ):Prop:=3^(89+m)∣target z false R+1
theorem nested {z m k R} (le:m≤k) (h:Ball z k R):Ball z m R:=
  dvd_trans (Nat.pow_dvd_pow 3 (Nat.add_le_add_left le 89)) h
theorem chart (z:Row) {m R:ℕ} (hit:Ball z m R):∃t:ℕ,
    3^(89+m)*(t+1)=2^m*(target z false R+1) ∧
    ∀b:Bool,T^[169+m+suffix z] (value b (donor t))=T^[clock z] (value b (axis z R)):=by
  obtain ⟨u,hu⟩:=hit
  have upos:0<u:=by
    by_contra! no
    have zero:u=0:=by omega
    simp [zero] at hu
  have vp:0<2^m*u:=by positivity
  let t:=2^m*u-1
  have plus:t+1=2^m*u:=by dsimp [t];omega
  have eq:3^(89+m)*(t+1)=2^m*(target z false R+1):=by rw [plus,hu];ring
  refine ⟨t,eq,fun b=>?_⟩
  have lo:3^m*(3^89*(t+1)-1+1)=2^m*(target z false R+1):=by
    have pos:0<3^89*(t+1):=by positivity
    rw [Nat.sub_add_cancel pos,show 3^m*(3^89*(t+1))=3^(89+m)*(t+1) by rw [pow_add];ring,eq]
  have hi:3^m*(3^86*(t+1)-1+1)=2^m*(target z true R+1):=by
    have pos:0<3^86*(t+1):=by positivity
    rw [Nat.sub_add_cancel pos]
    rw [pow_add,ratio] at eq
    nlinarith only [eq]
  rw [show 169+m+suffix z=suffix z+(m+169) by omega,
    Function.iterate_add_apply,Function.iterate_add_apply]
  cases b
  · change T^[suffix z] (T^[m] (T^[169] (donor t)))=_
    rw [low,WalletPumpedContacts.jump lo];exact exit_arm z false R
  · change T^[suffix z] (T^[m] (T^[169] (up (donor t))))=_
    rw [high,WalletPumpedContacts.jump hi];exact exit_arm z true R
#print axioms low
#print axioms high
#print axioms chart
end CollatzConjecture.WalletNestedSeed
