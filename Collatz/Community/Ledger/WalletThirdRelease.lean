import Collatz.Community.Ledger.WalletSecondReleasePurchase
namespace CollatzConjecture.WalletThirdRelease
open WalletSecondRelease (J E K)
open WalletWholeCalledExit (Y B O)
open WalletScaledSignedLift (physical)
open WalletMatchedCycles (follow)
open WalletMatchedReturn (periodic)
local notation "T" => shortcutStep
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
def N (v : ℕ) :=(Y v+112)/128-10
theorem stock (v : ℕ) : 0<N v ∧ N v≤2*B v :=by unfold N Y B;omega
private theorem first (t : ℕ) : follow 1 (192+3*t) (-10)=(-10,128+2*t):=
  periodic (by decide +kernel : follow 1 192 (-10)=(-10,128))
    (by decide +kernel : follow 1 3 (-10)=(-10,2)) t
theorem exotic : follow (3^51) 80 (1-5*3^51)=(0,51) :=by decide +kernel
theorem first_stage {t v u : ℕ} (axis : Y v+112=2^(J t)*(3*u)) :
  (T^[192+3*t] (N v):ℤ)= -10+3^(128+2*t)*(3*(u:ℤ)) :=by
  have power : (2:ℕ)^(J t)=128*2^(192+3*t) :=by
    rw [show J t=7+(192+3*t) by simp [J,←Nat.add_assoc],pow_add];rfl
  have large:1280≤Y v+112:=by unfold Y;omega
  have shape:Y v+112=128*(2^(192+3*t)*(3*u)):=by rw [axis,power];ring
  have an : N v+10=2^(192+3*t)*(3*u) :=by
    unfold N;rw [shape] at large ⊢
    rw [Nat.mul_div_cancel_left _ (by decide : 0<128),Nat.sub_add_cancel (by omega)]
  have st:(1:ℤ)*N v= -10+2^(192+3*t)*(3*(u:ℤ)) :=by
    have val:(N v:ℤ)+10=2^(192+3*t)*(3*(u:ℤ)):=by exact_mod_cast an
    linarith
  have h:=physical (n:=N v) (j:=192+3*t) (q:=1) (x:=-10) (u:=3*(u:ℤ)) (by decide) st
  norm_num only [Nat.cast_one,one_mul] at h
  rwa [first] at h

theorem second_stage {t v u w : ℕ} (axis : Y v+112=2^(J t)*(3*u))
    (second : 3^(E t)*(3*u)=5+2^148*w) :
    (T^[148+(192+3*t)] (N v):ℤ)= -5+3^96*(w:ℤ) :=by
  have first:=first_stage axis
  have ex:(3:ℤ)^(E t)*(3*(u:ℤ))=5+2^148*(w:ℤ):=by exact_mod_cast second
  rw [show E t=2+(128+2*t) by simp [E,←Nat.add_assoc],pow_add] at ex
  have st:(9:ℤ)*(T^[192+3*t] (N v):ℤ)= -85+2^148*(w:ℤ):=by linarith only [ex,first]
  have h:=physical (j:=148) (n:=T^[192+3*t] (N v)) (q:=9) (x:=-85) (u:=(w:ℤ)) (by decide) st
  norm_num only [Nat.cast_ofNat] at h
  rw [show follow 9 148 (-85)=(-45,98) by decide +kernel] at h
  change (9:ℤ)*(T^[148] (T^[192+3*t] (N v)):ℤ)= -45+3^98*(w:ℤ) at h
  rw [Function.iterate_add_apply];linarith only [h]

theorem third {t v u w z : ℕ} (axis : Y v+112=2^(J t)*(3*u))
    (second : 3^(E t)*(3*u)=5+2^148*w) (third : 3^147*w=1+2^80*z) :
    T^[80+(148+J t)] (Y v)=z ∧ T^[80+(148+(192+3*t))] (N v)=z :=by
  have fy:=(WalletSecondRelease.phases (s:=53) axis (by simpa only [K] using second)).1
  have fn:=second_stage axis second
  have ex:(3:ℤ)^147*(w:ℤ)=1+2^80*(z:ℤ):=by exact_mod_cast third
  change (T^[148+J t] (Y v):ℤ)= -1+3^147*(w:ℤ) at fy
  have sy:=physical (j:=80) (n:=T^[148+J t] (Y v)) (q:=1) (x:=0) (u:=(z:ℤ)) (by decide)
    (by norm_num only [Nat.cast_one,one_mul,zero_add];linarith only [fy,ex])
  have sn:=physical (j:=80) (n:=T^[148+(192+3*t)] (N v)) (q:=3^51) (x:=1-5*3^51)
    (u:=(z:ℤ)) (Odd.pow (by decide : Odd 3))
    (by push_cast;linear_combination (3:ℤ)^51*fn+ex)
  norm_num only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,one_mul] at sy sn
  rw [show follow 1 80 0=(0,0) by decide +kernel] at sy
  rw [show follow 2153693963075557766310747 80 (-10768469815377788831553734)=(0,51) by decide +kernel] at sn
  change (T^[80] (T^[148+J t] (Y v)):ℤ)=0+3^0*(z:ℤ) at sy
  change (2153693963075557766310747:ℤ)*(T^[80] (T^[148+(192+3*t)] (N v)):ℤ)=0+3^51*(z:ℤ) at sn
  constructor
  · rw [Function.iterate_add_apply];apply Int.ofNat_inj.mp;simpa only [pow_zero,one_mul,zero_add] using sy
  · rw [Function.iterate_add_apply];apply Int.ofNat_inj.mp;linarith only [sn]

theorem funded {t v u w z : ℕ} (below : ∀ h,0<h → h≤2*B v → ReachesOne h)
    (axis : Y v+112=2^(J t)*(3*u)) (second : 3^(E t)*(3*u)=5+2^148*w)
    (extra : 3^147*w=1+2^80*z) :
    ReachesOne (O v) ∧ ReachesOne (9*O v-1) ∧ ReachesOne (9*B v-1) :=by
  obtain ⟨a,b⟩:=third axis second extra
  exact WalletSecondReleasePurchase.reaches_of_native below (stock v).1 (stock v).2 (a.trans b.symm)

#print axioms exotic
#print axioms third
#print axioms funded
end CollatzConjecture.WalletThirdRelease
