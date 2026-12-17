import Collatz.Community.Ledger.WalletScaledSignedLift
namespace CollatzConjecture.WalletSecondRelease
open WalletMatchedCycles (follow)
open WalletMatchedReturn (periodic)
open WalletScaledSignedLift (physical)
open WalletWholeCalledExit (B O Y)
open WalletCalledSisterCore (D Z)
local notation "T" => shortcutStep
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
def J (t : ℕ) :=199+3*t
def E (t : ℕ) :=130+2*t
def K (s : ℕ) :=42+2*s
def N (v : ℕ) :=(Y v+112)/48-5

theorem stock (v : ℕ) : 0<N v ∧ N v≤2*B v :=by unfold N Y B;omega

private theorem firstY (t : ℕ) : follow 1 (J t) (-112)=(-7,E t) :=
  periodic (by decide +kernel : follow 1 199 (-112)=(-7,130))
    (by decide +kernel : follow 1 3 (-7)=(-7,2)) t
private theorem firstZ (t : ℕ) : follow 9 (J t) (-660)=(-45,E t) :=
  periodic (by decide +kernel : follow 9 199 (-660)=(-45,130))
    (by decide +kernel : follow 9 3 (-45)=(-45,2)) t
private theorem firstN (t : ℕ) : follow 1 (195+3*t) (-5)=(-5,E t) :=
  periodic (by decide +kernel : follow 1 195 (-5)=(-5,130))
    (by decide +kernel : follow 1 3 (-5)=(-5,2)) t

private theorem secondY (s : ℕ) : follow 1 (K s) (-2)=(-1,41+2*s) :=
  periodic (by decide +kernel : follow 1 42 (-2)=(-1,41))
   (by decide +kernel : follow 1 2 (-1)=(-1,2)) s
private theorem secondZ (s : ℕ) : follow 9 (K s) (-40)=(0,2) :=by
  simpa [K] using periodic (by decide +kernel : follow 9 42 (-40)=(0,2))
   (by decide +kernel : follow 9 2 0=(0,0)) s
private theorem secondN (s : ℕ) : follow 3 (K s) (-10)=(-3,40+2*s) :=
  periodic (by decide +kernel : follow 3 42 (-10)=(-3,40))
   (by decide +kernel : follow 3 2 (-3)=(-3,2)) s

theorem phases {t s v u w : ℕ} (axis : Y v+112=2^(J t)*(3*u))
    (exit2 : 3^(E t)*(3*u)=5+2^(K s)*w) :
    (T^[K s+J t] (Y v):ℤ)= -1+3^(41+2*s)*(w:ℤ) ∧
    (T^[K s+(195+3*t)] (N v):ℤ)= -1+3^(39+2*s)*(w:ℤ) ∧
    T^[K s+J t+18] (9*D v-1)=w :=by
  have ax : (Y v:ℤ)+112=2^(J t)*(3*(u:ℤ)) :=by exact_mod_cast axis
  have ex : (3:ℤ)^(E t)*(3*(u:ℤ))=5+2^(K s)*(w:ℤ) :=by exact_mod_cast exit2
  have fy:=physical (j:=J t) (n:=Y v) (q:=1) (x:=-112) (u:=3*(u:ℤ)) (by decide) (by push_cast;linarith)
  have az:(9:ℤ)*Z v=(Y v:ℤ)-548 :=by unfold Y Z;push_cast;ring
  have fz:=physical (j:=J t) (n:=Z v) (q:=9) (x:=-660) (u:=3*(u:ℤ)) (by decide) (by push_cast;linarith)
  have eqJ:J t=(195+3*t)+4:=by unfold J;omega
  have work:48*(N v+5)=2^(195+3*t)*(48*u) :=by
    rw [eqJ,pow_add] at axis
    unfold N;have large:240≤Y v+112:=by unfold Y;omega
    have shape:Y v+112=48*(2^(195+3*t)*u):=by norm_num at axis;linear_combination axis
    rw [shape] at large
    rw [shape,Nat.mul_div_cancel_left _ (by decide : 0<48),Nat.sub_add_cancel (by omega)]
    ring
  have an : (N v:ℤ)= -5+2^(195+3*t)*(u:ℤ) :=by
    have cast:(48:ℤ)*(N v+5)=2^(195+3*t)*(48*(u:ℤ)):=by exact_mod_cast work
    linarith
  have fn:=physical (j:=195+3*t) (n:=N v) (q:=1) (x:=-5) (u:=(u:ℤ)) (by decide) (by push_cast;linarith)
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at fy fz fn
  rw [firstY] at fy;rw [firstZ] at fz;rw [firstN] at fn
  simp only [one_mul] at fy fz fn
  have sy:=physical (j:=K s) (n:=T^[J t] (Y v)) (q:=1) (x:=-2) (u:=(w:ℤ)) (by decide) (by push_cast;linarith)
  have sz:=physical (j:=K s) (n:=T^[J t] (Z v)) (q:=9) (x:=-40) (u:=(w:ℤ)) (by decide) (by push_cast;linarith)
  have sn:=physical (j:=K s) (n:=T^[195+3*t] (N v)) (q:=3) (x:=-10) (u:=(w:ℤ)) (by decide) (by push_cast;linarith)
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at sy sz sn
  rw [secondY] at sy;rw [secondZ] at sz;rw [secondN] at sn
  simp only [Nat.cast_ofNat,one_mul] at sy sz sn
  rw [←Function.iterate_add_apply] at sy sz sn
  constructor
  · exact sy
  constructor
  · have pow:(3:ℤ)^(40+2*s)=3*3^(39+2*s):=by rw [show 40+2*s=(39+2*s)+1 by omega,pow_succ];ring
    rw [pow] at sn;linarith
  · rw [Function.iterate_add_apply,(WalletCalledSisterCore.arms v).2.2]
    exact_mod_cast (show (T^[K s+J t] (Z v):ℤ)=w by norm_num at sz;linarith)

#print axioms stock
#print axioms phases
end CollatzConjecture.WalletSecondRelease
