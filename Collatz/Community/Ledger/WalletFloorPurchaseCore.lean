import Collatz.Community.Ledger.WalletPumpPortfolioCore
namespace CollatzConjecture.WalletFloorBall
open WalletPortPumpWords (Arm shape arm rhs)
open WalletChartNaturalPorts (owner slope intercept forward)
open WalletCriticalSampleCheck (Row A S axis)
open WalletPumpedContacts (clock value)
open WalletChartNaturalPrice (W)
open WalletLadderWords (up)
structure Cell where
  b:Bool
  x:ℕ
  d:ℕ
  alpha:ℕ
  J:ℕ
  T:ℕ
  m:ℕ
  v:ℕ
  lo:Arm
  hi:Arm
  a:ℕ
  step:ℕ
def U (c:Cell) (R:ℕ):ℕ:=c.v+2^c.J*R
def admit (z:Row) (c:Cell):Prop:=
    shape c.d c.J c.lo (1-(c.x:ℤ)) ((intercept z c.b:ℤ)+1)=true ∧
    shape c.d c.J c.hi (-9*(c.x:ℤ)) ((intercept z (!c.b):ℤ)+1)=true ∧
    3^(c.m+c.lo.h+c.lo.g)*c.alpha=slope z c.b*3^c.T ∧
    3^(c.m+c.hi.h+c.hi.g)*(9*c.alpha)=slope z (!c.b)*3^c.T ∧
    3^c.lo.g*c.lo.w=slope z c.b*c.v ∧ 3^c.hi.g*c.hi.w=slope z (!c.b)*c.v ∧
    c.x<2^(c.d+c.m)*c.alpha ∧ c.step∣2^(c.d+c.m)*c.alpha ∧ c.step∣c.a+c.x ∧
    c.a<c.step ∧ 0<c.v ∧
    2^7*2^(c.d+c.m)*c.alpha*c.v≤3^c.T*W*A z ∧
    2^7*2^(c.d+c.m)*c.alpha*2^c.J≤3^c.T*W*S z
instance (z c):Decidable (admit z c):=by unfold admit;infer_instance

theorem bill {z c} (ok:admit z c) {R g e u C:ℕ} (val:U c R=3^(c.T+(2*g+e))*u)
    (start:C+c.x=2^(c.d+(c.m+(2*g+e)))*c.alpha*u) (pos:0<c.x):
    2^(7+g)*C<W*axis z R:=by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,lo,hi⟩:=ok
  let H:=2*g+e
  have pw:2^g*2^H≤3^H:=by
    calc
      _=8^g*2^e:=by dsimp [H];rw [pow_add,pow_mul,←Nat.mul_assoc,←mul_pow];rfl
      _≤9^g*3^e:=Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
      _=_:=by dsimp [H];rw [pow_add,pow_mul];rfl
  have aff:2^7*2^(c.d+c.m)*c.alpha*U c R≤3^c.T*W*axis z R:=by
    unfold U axis;linear_combination lo+R*hi
  have paid:3^(c.T+H)*(2^(7+g)*(C+c.x)) ≤ 3^(c.T+H)*(W*axis z R):=by
    calc
      _=(2^7*2^(c.d+c.m)*c.alpha*U c R)*(2^g*2^H):=by rw [start,val];dsimp [H];ring
      _≤(3^c.T*W*axis z R)*3^H:=Nat.mul_le_mul aff pw
      _=_:=by ring
  have full:=Nat.le_of_mul_le_mul_left paid (by positivity:0<3^(c.T+H))
  exact (Nat.mul_lt_mul_of_pos_left (by omega:C<C+c.x) (by positivity)).trans_le full

theorem register {M a x C:ℕ} (aM:a<M) (base:M∣a+x) (here:M∣C+x):∃n,C=a+M*n:=by
  have eq:Nat.ModEq M (C+x) (a+x):=(Nat.mod_eq_zero_of_dvd here).trans (Nat.mod_eq_zero_of_dvd base).symm
  have r:C%M=a:=Eq.trans (show C%M=a%M from Nat.ModEq.add_right_cancel' x eq) (Nat.mod_eq_of_lt aM)
  exact ⟨C/M,by rw [←r,Nat.mod_add_div]⟩

theorem receive {c:Cell} {z:Row} {A:Arm} {b:Bool} {m R u:ℕ} (eq0:3^(c.m+A.h+A.g)*m=slope z b*3^c.T)
    (inter:3^A.g*A.w=slope z b*c.v) (e:ℕ) (val:U c R=3^(c.T+e)*u):
    3^(c.m+e+A.h+A.g)*m*u=rhs c.J A (slope z b) R:=by
  calc
    _=(3^(c.m+A.h+A.g)*m)*(3^e*u):=by ring
    _=slope z b*U c R:=by rw [eq0,val];ring
    _=_:=by unfold rhs U;rw [inter];ring

theorem whole {z:Row} {c:Cell} (ok:admit z c) (xp:0<c.x) (g R:ℕ) (hit:3^(c.T+2*g)∣U c R):
    ∃e n:ℕ,let D:=c.a+c.step*n;let j:=c.d+(c.m+(2*g+e))+c.J
      0<D ∧ 2^(7+g)*D<W*axis z R ∧
      shortcutStep^[j] D=shortcutStep^[clock z] (value c.b (axis z R)) ∧
      shortcutStep^[j] (up D)=shortcutStep^[clock z] (value (!c.b) (axis z R)):=by
  obtain ⟨w,hw⟩:=hit
  have adm:=ok
  obtain ⟨sl,sh,el,eh,il,ih,space,period,res,small,vp,_,_⟩:=ok
  have nz:w≠0:=by rintro rfl;rw [Nat.mul_zero] at hw;unfold U at hw;omega
  obtain ⟨e,u,unit,form⟩:=Nat.exists_eq_pow_mul_and_not_dvd nz 3 (by decide)
  let H:=2*g+e
  let m:=c.m+H
  have val:U c R=3^(c.T+H)*u:=by rw [hw,form];dsimp [H];ring
  have upos:0<u:=by by_contra! bad;exact unit (show u=0 by omega ▸ dvd_zero _)
  let X:=2^(c.d+c.m)*c.alpha*(2^H*u)
  have xbig:c.x<X:=space.trans_le (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by positivity) upos))
  let D:=X-c.x
  have reg:D+c.x=2^(c.d+m)*c.alpha*u:=by
    dsimp only [D];rw [Nat.sub_add_cancel xbig.le];dsimp [X,m];ring
  have dp:0<D:=Nat.sub_pos_of_lt xbig
  obtain ⟨n,hn⟩:=register small res (show c.step∣D+c.x by dsimp [D];rw [Nat.sub_add_cancel xbig.le];exact dvd_mul_of_dvd_left period _)
  have low:=arm (X:=(D:ℤ)+1) sl (m:=m) (u:=u) (R:=R) (α:=c.alpha)
    (by have r:(D:ℤ)+c.x=2^(c.d+m)*c.alpha*u:=by exact_mod_cast reg
        linear_combination r) (receive el il H val)
  have high:=arm (X:=(up D:ℤ)+1) sh (m:=m) (u:=u) (R:=R) (α:=9*c.alpha)
    (by have r:(D:ℤ)+c.x=2^(c.d+m)*c.alpha*u:=by exact_mod_cast reg
        unfold up;rw [Nat.cast_sub (by omega:1≤9*D)];push_cast;linear_combination 9*r)
    (receive eh ih H val)
  have l:=forward low
  have h:=forward high
  have lowe:(intercept z c.b:ℤ)+1+(slope z c.b:ℤ)*R=(owner z c.b R:ℤ)+1:=by unfold owner;push_cast;ring
  have hie:(intercept z (!c.b):ℤ)+1+(slope z (!c.b):ℤ)*R=(owner z (!c.b) R:ℤ)+1:=by unfold owner;push_cast;ring
  rw [lowe,←WalletChartNaturalPorts.owner_eq] at l
  rw [hie,←WalletChartNaturalPorts.owner_eq] at h
  have lm:shortcutStep^[c.d+m+c.J] D=shortcutStep^[clock z] (value c.b (axis z R)):=by exact_mod_cast (add_right_cancel l).symm
  have hm:shortcutStep^[c.d+m+c.J] (up D)=shortcutStep^[clock z] (value (!c.b) (axis z R)):=by exact_mod_cast (add_right_cancel h).symm
  refine ⟨e,n,?_⟩
  rw [←hn];exact ⟨dp,bill adm val reg xp,lm,hm⟩
#print axioms whole
end CollatzConjecture.WalletFloorBall

namespace CollatzConjecture.WalletFloorAtlas
open WalletFloorBall (Cell)
inductive Kind | near | deep | reverse deriving Repr
structure Donor where
  x:ℕ
  d:ℕ
  h:ℕ
  hi:ℕ
  a:ℕ
  step:ℕ
def donor:Kind→Donor
  | .near=>⟨980269262,98,46,41,37674436402,38654705664⟩
  | .reverse=>⟨18918323918,88,34,42,290319321394,309237645312⟩
  | .deep=>⟨341633118158,108,51,42,6259232818,38654705664⟩

def cell (f:Kind) (b:Bool) (T J V w gL gH m:ℕ):Cell:=
  let d:=donor f
  let whi:=match f with | .near=>w/27 | .deep=>w/2187 | .reverse=>w*59049
  ⟨b,d.x,d.d,9,J,T,m,V,⟨d.h,gL,w⟩,⟨d.hi,gH,whi⟩,d.a,d.step⟩
structure Entry where
  f:Kind
  b:Bool
  T:ℕ
  J:ℕ
  V:ℕ
  w:ℕ
  gL:ℕ
  gH:ℕ
  m:ℕ
def Entry.toCell (k:Entry):Cell:=cell k.f k.b k.T k.J k.V k.w k.gL k.gH k.m
def test (z:WalletCriticalSampleCheck.Row) (k:Entry):Bool:=decide (WalletFloorBall.admit z k.toCell)
theorem positive (k:Entry):0<k.toCell.x:=by rcases k with ⟨f,b,t,j,v,w,gl,gh,m⟩;cases f <;> norm_num [Entry.toCell,cell,donor]
theorem stock (k:Entry):k.toCell.a=(donor k.f).a ∧ k.toCell.step=(donor k.f).step:=by constructor <;> rfl
end CollatzConjecture.WalletFloorAtlas

namespace CollatzConjecture.WalletFloorAtlas24HP0
open WalletFloorAtlas
set_option maxRecDepth 65000
set_option maxHeartbeats 8000000
def s0:List Entry:=[
  ⟨.reverse,true,48,54,9011326247574033,27033978742722099,32,15,13⟩,
  ⟨.near,false,51,54,9011326247574051,2189752278160494393,21,31,8⟩,
  ⟨.near,false,51,54,9011326247574043,2189752278160492449,21,31,8⟩]
theorem s0_ok:s0.all (test .k24)=true:=by decide +kernel
def cells:List Entry:=s0
theorem correct:cells.all (test .k24)=true:=by simp only [cells,List.all_append,s0_ok,Bool.and_self]
theorem count:cells.length=3:=by decide
#print axioms correct
end CollatzConjecture.WalletFloorAtlas24HP0
