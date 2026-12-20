import Collatz.Community.Ledger.WalletCriticalDualPorts
namespace CollatzConjecture.WalletClockQuotient
local notation "T" => shortcutStep
local notation "L" => shortcutSlope
theorem one (v:ℕ):T v/(if Even v then 1 else 3)=v/2:=by
  by_cases h:Even v
  · simp [shortcutStep,h]
  · unfold shortcutStep;rw [ite_eq_right h,ite_eq_right h];rw [Nat.even_iff] at h;omega
theorem quotient (j x:ℕ):T^[j] x/L j x=x/2^j:=by
  induction j generalizing x with
  | zero=>simp [shortcutSlope]
  | succ j ih=>
    let f:ℕ:=if Even x then 1 else 3
    rw [Function.iterate_succ_apply,shortcutSlope]
    change T^[j] (T x)/(f*L j (T x))=_
    rw [Nat.mul_comm f,←Nat.div_div_eq_div_mul,ih]
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm (2^j),←Nat.div_div_eq_div_mul,show T x/f=x/2 from one _,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm (2^j)]
theorem rem (j x:ℕ) (short:x<2^j):T^[j] x<L j x:=by
  have pos:0<L j x:=by rw [shortcutSlope_eq_three_pow];positivity
  exact (Nat.div_eq_zero_iff_lt pos).mp ((quotient j x).trans (Nat.div_eq_of_lt short))
theorem peel {j x y z:ℕ} (hit:T^[j] x=y+L j x*z):∃u:ℕ,x=u+2^j*z ∧ T^[j] u=y ∧ L j u=L j x:=by
  have lp:0<L j x:=by rw [shortcutSlope_eq_three_pow];positivity
  have need:z≤x/2^j:=by
    rw [←quotient,hit,Nat.add_mul_div_left _ _ lp];exact Nat.le_add_left _ _
  have low:2^j*z≤x:= (Nat.le_div_iff_mul_le (by positivity : 0<2^j)).mp need |> fun h=>by simpa [Nat.mul_comm] using h
  let u:=x-2^j*z
  have eq:x=u+2^j*z:=by dsimp [u];omega
  have sl:L j u=L j x:=(shortcutSlope_add_pow j u z).symm.trans (congrArg (L j) eq.symm)
  refine ⟨u,eq,?_,sl⟩
  have lift:=shortcutIterate_add_pow j u z
  rw [←eq,hit,sl] at lift
  omega
#print axioms quotient
#print axioms peel
end CollatzConjecture.WalletClockQuotient

namespace CollatzConjecture.WalletTernaryInverseScreen
open WalletLadderWords (C up)
local notation "T" => shortcutStep
local notation "L" => shortcutSlope
local notation "O" => shortcutOddCount
def first:ℕ:=3199029553
def second:ℕ:=2332092543641
def X (n:ℕ):ℕ:=first+3^19*n
def Y (n:ℕ):ℕ:=second+3^25*n
theorem seeds (n:ℕ):T^[20] (C n)=X n ∧ T^[20] (up (C n))=Y n:=by
  have p:C n=C 0+2^20*(3^10*n):=by unfold C;ring
  have q:up (C n)=up (C 0)+2^20*(3^12*n):=by
    rw [p,WalletDifferentSeeds.up_add _ _ (by decide:0<C 0)]
    ring
  have l:T^[20] (C 0)=first ∧ L 20 (C 0)=3^9:=by decide +kernel
  have h:T^[20] (up (C 0))=second ∧ L 20 (up (C 0))=3^13:=by decide +kernel
  constructor
  · rw [p,shortcutIterate_add_pow,l.1,l.2];unfold X;ring
  · rw [q,shortcutIterate_add_pow,h.1,h.2];unfold Y;ring
theorem line (n:ℕ):Y n+496=729*X n:=by unfold Y X first second;ring
theorem slopes (j n U:ℕ):T^[j] (X (n+2^j*U))=T^[j] (X n)+3^(19+O j (X n))*U ∧
    T^[j] (Y (n+2^j*U))=T^[j] (Y n)+3^(25+O j (Y n))*U:=by
  have x:X (n+2^j*U)=X n+2^j*(3^19*U):=by unfold X;ring
  have y:Y (n+2^j*U)=Y n+2^j*(3^25*U):=by unfold Y;ring
  rw [x,y,shortcutIterate_add_pow,shortcutIterate_add_pow,shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow,pow_add,pow_add];constructor <;> ring
theorem inverse {x y p q j n r:ℕ}
    (lo:T^[j] (X n)=x+3^p*r) (hi:T^[j] (Y n)=y+3^q*r)
    (cap:O j (X n)≤p) (cap':O j (Y n)≤q) (profile:q-O j (Y n)=6+(p-O j (X n))):
    ∃u:ℕ,T^[j] u=x ∧ T^[j] (729*u-496)=y ∧ O j u=O j (X n) ∧ O j (729*u-496)=O j (Y n) ∧
      u%3^(min 19 (p-O j (X n)))=first%3^(min 19 (p-O j (X n))):=by
  let h:=O j (X n)
  let h':=O j (Y n)
  let z:=3^(p-h)*r
  let v:=3^(q-h')*r
  have lx:T^[j] (X n)=x+L j (X n)*z:=by rw [lo,shortcutSlope_eq_three_pow];unfold z h;rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le cap]
  have ly:T^[j] (Y n)=y+L j (Y n)*v:=by rw [hi,shortcutSlope_eq_three_pow];unfold v h';rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le cap']
  obtain ⟨u,eu,lu,su⟩:=WalletClockQuotient.peel lx
  obtain ⟨w,ew,lw,sw⟩:=WalletClockQuotient.peel ly
  have scale:v=729*z:=by unfold v z;change q-h'=6+(p-h) at profile;rw [profile,pow_add];ring
  have slope:=line n
  rw [eu,ew,scale] at slope
  have corrected:w+496=729*u:=by nlinarith only [slope]
  have wt:729*u-496=w:=by omega
  rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow] at su sw
  have ou:O j u=O j (X n):=Nat.pow_right_injective (by decide:2≤3) su
  have ow:O j w=O j (Y n):=Nat.pow_right_injective (by decide:2≤3) sw
  refine ⟨u,lu,wt ▸ lw,ou,wt ▸ ow,?_⟩
  let M:=3^(min 19 (p-h))
  have s:M∣2^j*z:=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (Nat.min_le_right _ _)) r) _
  have t:M∣3^19*n:=dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (Nat.min_le_left _ _)) n
  have mod (a b:ℕ) (dv:M∣b):(a+b)%M=a%M:=by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,Nat.add_zero,Nat.mod_mod]
  change u%M=first%M
  calc
    _=(u+2^j*z)%M:=(mod _ _ s).symm
    _=X n%M:=congrArg (·%M) eu.symm
    _=_:=mod _ _ t
#print axioms inverse
end CollatzConjecture.WalletTernaryInverseScreen

namespace CollatzConjecture.WalletTernaryInverseBudget
open WalletTernaryInverseScreen (X Y)
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
theorem lower {x y p q j n u r M:ℕ}
    (lo:∀t:ℕ,T^[j] (X (n+2^j*u*t))=x+3^p*(r+M*t))
    (hi:∀t:ℕ,T^[j] (Y (n+2^j*u*t))=y+3^q*(r+M*t)):
    3^(19+O j (X n))*u=3^p*M ∧ 3^(25+O j (Y n))*u=3^q*M:=by
  have l:=lo 1;have h:=hi 1;have l0:=lo 0;have h0:=hi 0
  simp only [Nat.mul_zero,Nat.add_zero] at l0 h0
  simp only [Nat.mul_one] at l h
  have both:=WalletTernaryInverseScreen.slopes j n u
  rw [both.1,l0,Nat.mul_add,←Nat.add_assoc] at l
  rw [both.2,h0,Nat.mul_add,←Nat.add_assoc] at h
  exact ⟨Nat.add_left_cancel l,Nat.add_left_cancel h⟩
private theorem v3pow (v:ℕ):(3^v:ℕ).factorization 3=v:=by simp [Nat.factorization_pow,Nat.Prime.factorization_self Nat.prime_three]
private theorem times (h u:ℕ) (up:0<u):(3^h*u).factorization 3=h+u.factorization 3:=by
  rw [Nat.factorization_mul (by positivity) up.ne',Finsupp.add_apply,v3pow]
theorem size {p q h h' u M:ℕ} (up:0<u) (mp:0<M)
    (left:3^(19+h)*u=3^p*M) (right:3^(25+h')*u=3^q*M):
    h+19≤p+M.factorization 3 ∧ h'+25≤q+M.factorization 3 ∧
      (M.factorization 3≤19 → q-h'=6+(p-h)):=by
  have ll:=congrArg (fun n:ℕ=>n.factorization 3) left
  have rr:=congrArg (fun n:ℕ=>n.factorization 3) right
  simp only [times _ _ up,times _ _ mp] at ll rr
  omega
theorem clock {p h u M S j g:ℕ} (up:0<u) (mp:0<M)
    (same:3^(19+h)*u=3^p*M) (limit:M.factorization 3≤g)
    (cost:61917364224*(2^j*u)≤2^30*(S*M)) :
    61917364224*2^j≤2^30*S*3^g:=by
  have t:=congrArg (fun n:ℕ=>n.factorization 3) same
  simp only [times _ _ up,times _ _ mp] at t
  have bound:19+h≤p+g:=by omega
  have kp:3^(19+h)≤(3^p:ℕ)*3^g:=by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) bound
  have cm:M≤u*3^g:=by
    apply Nat.le_of_mul_le_mul_left _ (show 0<3^p by positivity)
    calc
      _=3^(19+h)*u:=same.symm
      _≤(3^p*3^g)*u:=Nat.mul_le_mul_right _ kp
      _=_:=by ring
  apply Nat.le_of_mul_le_mul_right _ up
  calc
    _=61917364224*(2^j*u):=by ring
    _≤2^30*(S*M):=cost
    _≤2^30*(S*(u*3^g)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cm)
    _=_:=by ring
#print axioms clock
#print axioms lower
#print axioms size
end CollatzConjecture.WalletTernaryInverseBudget

namespace CollatzConjecture.WalletTernaryClockAlignment
open WalletLadderWords (C up)
local notation "T" => shortcutStep
private theorem twos (a:ℕ) {m:ℕ} (hm:Odd m):(2^a*m).factorization 2=a:=by
  rw [Nat.factorization_mul (by positivity) hm.pos.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat]
  simp [Nat.factorization_pow,Nat.Prime.factorization_self Nat.prime_two]
theorem alignment {J n v x p r M:ℕ} (om:Odd M) (vp:0<v)
    (hit:∀t:ℕ,T^[J] (C (n+v*t))=x+3^p*(r+M*t)) :
    ∃j u,Odd u ∧ J=20+j ∧ v=2^j*u:=by
  obtain ⟨j,u,ou,shape⟩:=Nat.exists_eq_two_pow_mul_odd vp.ne'
  refine ⟨j,u,ou,?_,shape⟩
  have base:=hit 0; simp only [Nat.mul_zero,Nat.add_zero] at base
  have far:=hit (2^J)
  have arg:C (n+v*2^J)=C n+2^J*(61917364224*v):=by unfold C;ring
  rw [arg,shortcutIterate_add_pow,base,Nat.mul_add,←Nat.add_assoc] at far
  have diff:=Nat.add_left_cancel far
  rw [shortcutSlope_eq_three_pow,shape] at diff
  let h:=shortcutOddCount J (C n)
  have eq:2^(20+j)*(3^h*(3^10*u))=2^J*(3^p*M):=by
    calc
      _=3^h*(61917364224*(2^j*u)):=by rw [pow_add];ring
      _=3^p*(M*2^J):=diff
      _=_:=by ring
  have a:=congrArg (fun z:ℕ=>z.factorization 2) eq
  rw [twos _ (((by decide:Odd 3).pow).mul (((by decide:Odd 3).pow).mul ou)),
      twos _ (((by decide:Odd 3).pow).mul om)] at a
  exact a.symm
#print axioms alignment
end CollatzConjecture.WalletTernaryClockAlignment
