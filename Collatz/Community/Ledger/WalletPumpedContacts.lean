import Collatz.Community.Ledger.WalletCriticalSampleCheck
namespace CollatzConjecture.WalletPumpedContacts
open WalletCriticalSampleCheck (Row A S axis)
open WalletLadderWords (C up)
local notation "T" => shortcutStep
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
def clock : Row → ℕ | .r29=>24 | .r40=>30 | .k24=>42
def suffix : Row → ℕ | .r29=>52 | .r40=>52 | .k24=>54
def gain : Row → ℕ | .r29=>4 | .r40=>2 | .k24=>4
def w : Row → Bool → ℕ
  | .r29,false=>614204833638270464 | .r29,true=>68244981515363384
  | .r40,false=>51827117580173960 | .r40,true=>5758568620019328
  | .k24,false=>729917426053497482 | .k24,true=>81101936228166386
def stride (z:Row) (b:Bool):ℕ:=2^(suffix z)*3^(gain z-(if b then 2 else 0))
def input (u:ℕ):ℕ:=C (79341+2^17*u)
def value (b:Bool) (x:ℕ):ℕ:=if b then up x else x
def base (b:Bool):ℕ:=if b then 4616115714182 else 41545041427646
def slope (b:Bool):ℕ:=if b then 3^27 else 3^29
def target (z:Row) (b:Bool) (R:ℕ):ℕ:=w z b+stride z b*R
def port (b:Bool) (u:ℕ):ℕ:=base b+slope b*u
theorem entry (b:Bool) (u:ℕ):T^[37] (value b (input u))=port b u:=by
  have raw:input u=C 79341+61917364224*2^17*u:=by unfold input C;ring
  have pos:0<C 79341:=by decide
  cases b
  · change T^[37] (input u)=_
    rw [raw,show 61917364224*2^17*u=2^37*(3^10*u) by ring]
    rw [WalletDifferentSeeds.lift (z:=41545041427646) (by decide +kernel) (o:=19) (by decide +kernel)]
    simp [port,slope,base] <;> ring
  · change T^[37] (up (input u))=_
    rw [raw,WalletDifferentSeeds.up_add _ _ pos,
      show 9*(61917364224*2^17*u)=2^37*(3^12*u) by ring]
    rw [WalletDifferentSeeds.lift (z:=4616115714182) (by decide +kernel) (o:=15) (by decide +kernel)]
    simp [port,slope,base] <;> ring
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
private theorem odd_run (m t:ℕ) (pos:0<t):T^[m] (2^m*t-1)=3^m*t-1:=by
  induction m generalizing t with
  | zero=>simp
  | succ m ih=>
    have hp:0<2^m*t:=by positivity
    have step:T (2*(2^m*t)-1)=3*(2^m*t)-1:=by simp only [shortcutStep,Nat.even_iff];split <;> omega
    rw [Function.iterate_succ_apply,show 2^(m+1)*t=2*(2^m*t) by ring,step,
      show 3*(2^m*t)=2^m*(3*t) by ring,ih (3*t) (by omega)]
    ring_nf
theorem jump {m a b:ℕ} (eq:3^m*(a+1)=2^m*(b+1)):T^[m] a=b:=by
  have cop:Nat.Coprime (2^m) (3^m):=((by decide : Nat.Coprime 2 3).pow_left m).pow_right m
  obtain ⟨t,ht⟩:=cop.dvd_of_dvd_mul_left (show 2^m ∣ 3^m*(a+1) from ⟨b+1,eq⟩)
  have pos:0<t:=by
    by_contra! no
    have ht0:t=0:=by omega
    simp [ht0] at ht
  have out:b+1=3^m*t:=by
    rw [ht,show 3^m*(2^m*t)=2^m*(3^m*t) by ring] at eq
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) eq).symm
  rw [show a=2^m*t-1 by omega,odd_run _ _ pos];omega
theorem contact (z:Row) {m R u:ℕ}
    (eq:3^m*(port false u+1)=2^m*(target z false R+1)) (b:Bool):
    T^[37+m+suffix z] (value b (input u))=T^[clock z] (value b (axis z R)):=by
  have both:3^m*(port b u+1)=2^m*(target z b R+1):=by
    cases b
    · exact eq
    · have one:port false u+1=9*(port true u+1):=by simp [port,base,slope] <;> ring
      have two:target z false R+1=9*(target z true R+1):=by cases z <;> simp [target,w,stride,suffix,gain] <;> ring
      rw [one,two] at eq; nlinarith only [eq]
  rw [show 37+m+suffix z=suffix z+(m+37) by omega,Function.iterate_add_apply,
    Function.iterate_add_apply,entry,jump both,exit_arm]
#print axioms entry
#print axioms exit_arm
#print axioms jump
#print axioms contact
end CollatzConjecture.WalletPumpedContacts
