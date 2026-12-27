import Collatz.Community.Ledger.WalletFloorPurchaseCore
namespace CollatzConjecture.WalletGlobalFloorFamily
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
open WalletPortPumpWords (arm shape rhs Arm)
open WalletChartNaturalPorts (forward)
open WalletFloorAtlas (donor Kind)
open WalletLadderWords (up)
def B (h:ℕ):ℕ:=82+288*h
def U (h:ℕ):ℕ:=291+1024*h
def candidate (e u:ℕ):ℕ:=9*2^(98+e)*u-980269262
def lowArm:Arm:=⟨46,4,7857⟩
def highArm:Arm:=⟨41,5,291⟩
theorem buyer (h:ℕ):shortcutStep^[5] (B h)=71+243*h ∧ shortcutStep^[5] (up (B h))=623+2187*h:=by
  have lo:B h=82+2^5*(9*h):=by unfold B;ring
  have hi:up (B h)=737+2^5*(81*h):=by unfold B up;omega
  rw [hi,lo,WalletDifferentSeeds.lift (z:=71) (by decide +kernel) (o:=3) (by decide +kernel),
      WalletDifferentSeeds.lift (z:=623) (by decide +kernel) (o:=3) (by decide +kernel)]
  constructor <;> ring
theorem start {u:ℕ} (e:ℕ) (hu:0<u):0<candidate e u ∧ candidate e u+980269262=9*2^(98+e)*u:=by
  have le:980269262<9*2^(98+e)*u:=by
    calc
      _<9*2^98:=by decide +kernel
      _≤9*2^(98+e):=by gcongr;omega
      _≤_:=Nat.le_mul_of_pos_right _ hu
  exact ⟨Nat.sub_pos_of_lt le,Nat.sub_add_cancel le.le⟩
theorem index {u:ℕ} (e:ℕ) (pos:0<u):∃n,candidate e u=(donor .near).a+(donor .near).step*n:=by
  apply WalletFloorBall.register (x:=980269262) (by decide) (by decide)
  rw [(start e pos).2]
  have b:(donor .near).step∣9*2^98:=by decide +kernel
  convert dvd_mul_of_dvd_left b (2^e*u) using 1;ring

theorem paths {e u h:ℕ} (reg:U h=3^(45+e)*u):
    shortcutStep^[108+e] (candidate e u)=shortcutStep^[5] (up (B h)) ∧
    shortcutStep^[108+e] (up (candidate e u))=shortcutStep^[5] (B h):=by
  have pos:0<u:=by
    apply Nat.pos_of_ne_zero; rintro rfl; rw [Nat.mul_zero] at reg;unfold U at reg;omega
  have L:shape 98 10 lowArm (1-980269262) 624=true:=by decide +kernel
  have H:shape 98 10 highArm (-9*980269262) 72=true:=by decide +kernel
  have r:(candidate e u:ℤ)+980269262=9*2^(98+e)*(u:ℤ):=by exact_mod_cast (start e pos).2
  have lo:=arm L (m:=e) (u:=u) (R:=h) (α:=9) (S:=2187) (X:=(candidate e u:ℤ)+1)
    (by linear_combination r) (by change 3^(e+46+4)*9*u=3^4*7857+2^10*2187*h
                                  unfold U at reg
                                  symm;linear_combination (3:ℕ)^7*reg)
  have pp:0<candidate e u:=(start e pos).1
  have hi:=arm H (m:=e) (u:=u) (R:=h) (α:=81) (S:=243) (X:=(up (candidate e u):ℤ)+1)
    (by unfold up;rw [Nat.cast_sub (by omega:1≤9*candidate e u)];push_cast;linear_combination 9*r)
    (by change 3^(e+41+5)*81*u=3^5*291+2^10*243*h
        unfold U at reg
        symm;linear_combination (3:ℕ)^5*reg)
  obtain ⟨a,b⟩:=buyer h
  rw [a,b]
  have el:=forward lo
  have eh:=forward hi
  rw [show 98+e+10=108+e by omega] at el eh
  constructor <;> omega

theorem ratio {e u h:ℕ} (reg:U h=3^(45+e)*u):
    3^(45+e)*candidate e u<2^(58+(45+e))*B h:=by
  have pos:0<u:=by
    apply Nat.pos_of_ne_zero; rintro rfl; rw [Nat.mul_zero] at reg;unfold U at reg;omega
  have comparison:9*U h<32*B h:=by unfold U B;omega
  calc
    _<3^(45+e)*(candidate e u+980269262):=Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _=2^(98+e)*(9*U h):=by rw [(start e pos).2,reg];ring
    _<2^(98+e)*(32*B h):=Nat.mul_lt_mul_of_pos_left comparison (by positivity)
    _=_:=by ring
private theorem not_equal {x y a:ℕ} (ha:0<a) (eq:3*(x+a)=2*(y+a)):x<y:=by omega
theorem next (e u:ℕ) (hu:0<u):
    3*(candidate (e+1) u+980269262)=2*(candidate e (3*u)+980269262) ∧
    candidate (e+1) u<candidate e (3*u):=by
  have a:0<3*u:=by omega
  have eq:3*(candidate (e+1) u+980269262)=2*(candidate e (3*u)+980269262):=by
    rw [(start _ hu).2,(start _ a).2];ring
  exact ⟨eq,not_equal (by decide) eq⟩

theorem price {D B K F t T g:ℕ} (ratio:3^t*D<2^(58+t)*B)
    (pk:0<K) (margin:K*2^(58+T)≤F*3^T) (depth:T+2*g≤t):
    2^g*K*D<F*B:=by
  obtain ⟨e,he⟩:=Nat.exists_eq_add_of_le depth
  have scale:2^g*2^(2*g+e)≤3^(2*g+e):=by
    calc
      _=8^g*2^e:=by rw [pow_add,pow_mul,←Nat.mul_assoc,←mul_pow];rfl
      _≤9^g*3^e:=Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
      _=_:=by rw [pow_add,pow_mul];rfl
  have lt:3^t*(2^g*K*D)<3^t*(F*B):=by
    calc
      _=(2^g*K)*(3^t*D):=by ring
      _<(2^g*K)*(2^(58+t)*B):=Nat.mul_lt_mul_of_pos_left ratio (by positivity)
      _=(K*2^(58+T))*(2^g*2^(2*g+e))*B:=by rw [he];ring
      _≤(F*3^T)*3^(2*g+e)*B:=Nat.mul_le_mul_right _ (Nat.mul_le_mul margin scale)
      _=_:=by rw [he];ring
  exact Nat.lt_of_mul_lt_mul_left lt
theorem defect {e u h:ℕ} (reg:U h=3^(45+e)*u):let D:=candidate e u
    3^(45+e)*D+(3^(45+e)*980269262+5*2^(98+e))=2^(58+(45+e))*B h:=by
  have pos:0<u:=by apply Nat.pos_of_ne_zero; rintro rfl;rw [Nat.mul_zero] at reg;unfold U at reg;omega
  have base:9*U h+5=32*B h:=by unfold U B;omega
  calc
    _=3^(45+e)*(candidate e u+980269262)+5*2^(98+e):=by ring
    _=2^(98+e)*(9*U h+5):=by rw [(start _ pos).2,reg];ring
    _=_:=by rw [base];ring

private theorem percent {a b l:ℕ} (eq:a+l=b) (loss:100*l≤b):99*b≤100*a:=by omega
theorem lower {e u h:ℕ} (reg:U h=3^(45+e)*u):
    99*(2^(58+(45+e))*B h)≤100*(3^(45+e)*candidate e u):=by
  have pos:0<u:=by apply Nat.pos_of_ne_zero; rintro rfl;rw [Nat.mul_zero] at reg;unfold U at reg;omega
  have nr:100*980269262≤2^(98+e)*u:=by
    calc
      _≤2^98:=by decide +kernel
      _≤2^(98+e):=by gcongr;omega
      _≤_:=Nat.le_mul_of_pos_right _ pos
  have base:U h+500≤32*B h:=by unfold U B;omega
  apply percent (defect reg)
  calc
    _=3^(45+e)*(100*980269262)+500*2^(98+e):=by ring
    _≤3^(45+e)*(2^(98+e)*u)+500*2^(98+e):=by gcongr
    _=2^(98+e)*(U h+500):=by rw [reg];ring
    _≤2^(98+e)*(32*B h):=Nat.mul_le_mul_left _ base
    _=_:=by ring

theorem early {d b K F t T:ℕ} (lo:99*(2^(58+t)*b)≤100*(3^t*d))
    (bound:100*F*3^T≤99*K*2^(58+T)) (before:t≤T):F*b≤K*d:=by
  obtain ⟨e,rfl⟩:=Nat.exists_eq_add_of_le before
  have price:100*F*3^t≤99*K*2^(58+t):=by
    apply Nat.le_of_mul_le_mul_left (c:=2^e) _ (by positivity)
    calc
      _≤3^e*(100*F*3^t):=Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _=100*F*3^(t+e):=by ring
      _≤_:=bound
      _=_:=by ring
  apply Nat.le_of_mul_le_mul_left (c:=100*3^t) _ (by positivity)
  calc
    _=(100*F*3^t)*b:=by ring
    _≤(99*K*2^(58+t))*b:=Nat.mul_le_mul_right _ price
    _=K*(99*(2^(58+t)*b)):=by ring
    _≤K*(100*(3^t*d)):=Nat.mul_le_mul_left _ lo
    _=_:=by ring
#print axioms defect
#print axioms lower
#print axioms early
#print axioms paths
#print axioms ratio
#print axioms next
#print axioms price
end CollatzConjecture.WalletGlobalFloorFamily

namespace CollatzConjecture.WalletGlobalFloorThresholds
open WalletGlobalFloorFamily (candidate U B ratio lower price early)
inductive Tariff | shield | retained | marked
def denominator:Tariff→ℕ
  | .shield=>2^30 | .retained=>1 | .marked=>1
def numerator:Tariff→ℕ
  | .shield=>1 | .retained=>1
  | .marked=>985396197313679713038786429090260988109145643333612735294308052108841611566674913189537905706532865
def last:Tariff→ℕ | .shield=>47 | .retained=>99 | .marked=>661
theorem margin (v:Tariff):numerator v*2^(58+(last v+1))≤denominator v*3^(last v+1) ∧
    100*denominator v*3^(last v)≤99*numerator v*2^(58+last v):=by cases v <;> decide +kernel
theorem affordable (v:Tariff) {e u h:ℕ} (reg:U h=3^(45+e)*u):
    numerator v*candidate e u<denominator v*B h ↔ last v<45+e:=by
  have hp:0<numerator v:=by cases v <;> decide
  constructor
  · intro win;by_contra! small
    exact (Nat.not_lt_of_ge (early (lower reg) (margin v).2 small)) win
  · intro large
    have paid:=price (g:=0) (ratio reg) hp (margin v).1 (by omega)
    simpa using paid
theorem graded (v:Tariff) {e u h g:ℕ} (reg:U h=3^(45+e)*u) (large:last v+1+2*g≤45+e):
    2^g*numerator v*candidate e u<denominator v*B h:=
  price (ratio reg) (by cases v <;> decide) (margin v).1 large
#print axioms affordable
#print axioms graded
end CollatzConjecture.WalletGlobalFloorThresholds
