import Collatz.Community.Ledger.WalletNestedPrice
namespace CollatzConjecture.WalletNestedExactSlope
open WalletCriticalSampleCheck (Row A S axis)
open WalletNestedSeed (Ball donor n target stride w suffix)
def W:ℕ:=2^30
def D:ℕ:=61917364224
def rebate:ℕ:=415666595651534
def a:Row→ℕ | .r29=>169 | .r40=>154 | .k24=>151
def b:Row→ℕ | .r29=>87 | _=>85
def px:Row→ℕ | .r29=>6561 | .r40=>23887872 | .k24=>191102976
def N (z:Row) (g m:ℕ):ℕ:=2^(g+m+a z)
def E (z:Row) (m:ℕ):ℕ:=3^(m+b z)
def anchor (z:Row) (R:ℕ):ℕ:=px z*(target z false R+1)
def Realized (z:Row) (m R t:ℕ):Prop:=3^(89+m)*(t+1)=2^m*(target z false R+1)

theorem full_donor (t:ℕ):donor t+rebate=D*2^149*(t+1):=by
  unfold donor n D rebate WalletLadderWords.C;omega

theorem norm (z g m R t) (hit:Realized z m R t):
    E z m*(2^g*(donor t+rebate))=N z g m*anchor z R:=by
  have base:3^(b z)*(D*2^149)=2^(a z)*px z*3^89:=by cases z <;> decide +kernel
  have mass : E z m*(2^g*(D*2^149))*2^m=N z g m*px z*3^(89+m):=by
    unfold E N
    rw [pow_add 3 m, pow_add 2 (g+m), pow_add 2 g, pow_add 3 89]
    linear_combination 3^m*2^g*2^m*base
  unfold Realized at hit
  rw [full_donor]
  apply Nat.eq_of_mul_eq_mul_left (show 0<3^(89+m) by positivity)
  calc
    _ = (E z m*(2^g*(D*2^149)))*(3^(89+m)*(t+1)):=by ring
    _ = (E z m*(2^g*(D*2^149))*2^m)*(target z false R+1):=by rw [hit];ring
    _ = _:=by rw [mass];unfold anchor;ring

theorem offsets (z:Row) (R:ℕ):
    anchor z R<W*axis z R+rebate ∧ W*axis z R≤anchor z R+448528384:=by
  have base:px z*(w z false+1)<W*A z+rebate ∧ W*A z≤px z*(w z false+1)+448528384:=by
    cases z <;> decide +kernel
  have inc:px z*stride z false=W*S z:=by cases z <;> decide +kernel
  unfold anchor target axis
  constructor
  · linear_combination base.1+R*inc
  · linear_combination base.2-R*inc

theorem pays {z g m R t} (hit:Realized z m R t) (cheap:N z g m≤E z m):
    2^g*donor t<W*axis z R:=by
  have charge:=norm z g m R t hit
  have np:=Nat.mul_le_mul_right (anchor z R) cheap
  have fee:=Nat.mul_lt_mul_of_pos_left (offsets z R).1 (show 0<E z m by unfold E;positivity)
  have si:rebate≤2^g*rebate:=Nat.le_mul_of_pos_left _ (by positivity)
  apply Nat.lt_of_mul_lt_mul_left (a:=E z m)
  nlinarith only [charge,np,fee,Nat.mul_le_mul_left (E z m) si]

theorem tiny {z g m R t} (ball:Ball z m R) (hit:Realized z m R t)
    (bargain:2^g*donor t<W*axis z R) (expensive:E z m<N z g m):
    2^(136+m)*(N z g m-E z m)<N z g m:=by
  obtain ⟨v,vt⟩:=ball
  have vv:0<v:=by
    by_contra! zero
    have vz:v=0:=by omega
    rw [vz,Nat.mul_zero] at vt
    omega
  have index:t+1=2^m*v:=by
    apply Nat.eq_of_mul_eq_mul_left (show 0<3^(89+m) by positivity)
    change 3^(89+m)*(t+1)=2^m*(target z false R+1) at hit
    rw [hit,vt];ring
  have big:D*2^149*2^m≤donor t+rebate:=by
    rw [full_donor,index]
    calc
      _≤D*2^149*2^m*v:=Nat.le_mul_of_pos_right _ vv
      _=_:=by ring
  have reb:(rebate+448528384)*2^136<D*2^149:=by decide +kernel
  have lower:2^(136+m)*(2^g*(rebate+448528384))<2^g*(donor t+rebate):=by
    have a:=Nat.mul_lt_mul_of_pos_right reb (show 0<2^m by positivity)
    have c:=Nat.mul_lt_mul_of_pos_left (a.trans_le big) (show 0<2^g by positivity)
    rw [pow_add];linear_combination c
  have endpoint:= (offsets z R).2
  have boost:448528384≤2^g*448528384:=Nat.le_mul_of_pos_left _ (by positivity)
  have add : 2^g*(donor t+rebate)<anchor z R+2^g*(rebate+448528384):=by nlinarith only [endpoint,bargain,boost]
  have main:=norm z g m R t hit
  have sub:=Nat.sub_add_cancel expensive.le
  let V:=2^g*(donor t+rebate)
  let extra:=2^g*(rebate+448528384)
  change E z m*V=N z g m*anchor z R at main
  change V<anchor z R+extra at add
  change 2^(136+m)*extra<V at lower
  have npos:0<N z g m:=by unfold N;positivity
  have vpos:0<V:=by dsimp [V];unfold rebate;positivity
  have dlt:(N z g m-E z m)*V<N z g m*extra:=by
    have more:=Nat.mul_lt_mul_of_pos_left add npos
    have er:=congrArg (fun x:ℕ=>x*V) sub
    nlinarith only [more,main,er]
  have out: (2^(136+m)*(N z g m-E z m))*V < N z g m*V:=by
    have low:=Nat.mul_lt_mul_of_pos_left lower npos
    have upper:=Nat.mul_lt_mul_of_pos_left dlt (show 0<2^(136+m) by positivity)
    nlinarith only [low,upper]
  exact Nat.lt_of_mul_lt_mul_right out

#print axioms norm
#print axioms pays
#print axioms tiny
end CollatzConjecture.WalletNestedExactSlope
