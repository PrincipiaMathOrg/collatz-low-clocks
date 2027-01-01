import Collatz.Community.Ledger.WalletTernaryPower
import Collatz.Community.Ledger.WalletMixedPhaseRealization
import Collatz.Community.Ledger.WalletTernaryEscape
import Collatz.Community.Ledger.WalletWholeWindow
import Collatz.Community.Ledger.WalletStaticOwnerReference

namespace CollatzConjecture.WalletDenseTritPower
theorem negative {k b t H:ℕ} (hk:0<k) (hb:¬3∣b) (ht:¬3∣t) :
    ∃ a≥H, 3^k∣2^a*b+t :=by
  have pos:1≤3^k:=Nat.one_le_pow _ _ (by decide)
  have div:3∣3^k:=dvd_pow_self _ (by omega)
  have prev:3^k-1+1=3^k:=Nat.sub_add_cancel pos
  have nd:¬3∣3^k-1:=by omega
  have prod:¬3∣t*(3^k-1):=by
    intro h
    rcases (Nat.Prime.dvd_mul (by decide:Nat.Prime 3)).mp h with h|h
    · exact ht h
    · exact nd h
  obtain ⟨a,large,hit⟩:=WalletTernaryPower.scaled k (t*(3^k-1)) b H (.inr prod) hb
  have eq:t*(3^k-1)+t=t*3^k:=by simpa only [Nat.mul_add,Nat.mul_one] using congrArg (t*·) prev
  refine ⟨a,large,Nat.modEq_zero_iff_dvd.mp ?_⟩
  apply (hit.add_right t).trans
  rw [eq]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
def D (v:ℕ):=3^130*(2416530168341+112)-7*2^199+3^156*v
theorem unit (v:ℕ):¬3∣D v:=by
  unfold D
  have h:3∣3^156*v:=dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  norm_num at *
  omega
theorem every (h v H:ℕ) : ∃ a≥H,3^(156+h)∣2^a*D v+2^200 :=
  negative (by omega) (unit v) (by decide +kernel)
#print axioms negative
#print axioms every
end CollatzConjecture.WalletDenseTritPower

namespace CollatzConjecture.WalletDenseTritGrid
open WalletDenseTritPower (D)
set_option exponentiation.threshold 1200
set_option maxRecDepth 5000
def b : ℕ := 170422476850
def chartWord : ℕ := 11650842
def lhs (a m v : ℕ) := 2^(20+m)*(2^a*D v+2^200)
def rhs (m : ℕ) := 2^200*3^m*(chartWord+3^15*b)
def Fits (a m v : ℕ) := lhs a m v≡rhs m [MOD 3^(m+25)]
private theorem vary (a m v x:ℕ) :
    lhs a m (v+x)=lhs a m v + 3^156*2^(20+m+a)*x :=by
  unfold lhs D;rw [pow_add (2:ℕ) (20+m) a];ring
private theorem solve {p q c A B : ℕ} (cop:c.Coprime q) (pos:0<c*q) (ha:p∣A) (hb:p∣B) :
    ∃ x,A+p*c*x≡B [MOD p*q] :=by
  obtain ⟨u,rfl⟩:=ha
  obtain ⟨v,rfl⟩:=hb
  obtain ⟨x,h⟩:=WalletMixedPhaseRealization.affine cop u v pos
  use x
  convert Nat.ModEq.mul_left' p h using 1 <;> ring
theorem selection (h v H:ℕ) : ∃ a≥H, 156+h≤2*a+256 ∧
    ∃ n,Fits a (2*a+256) (v+3^h*n) :=by
  obtain ⟨a,large,hit⟩:=WalletDenseTritPower.every h v (H+156+h)
  let m:=2*a+256
  have depth:156+h≤ m:=by dsimp [m];omega
  let p:=3^(156+h)
  let q:=3^(m+25-(156+h))
  let c:=2^(20+m+a)
  have ha:p∣lhs a m v:=dvd_mul_of_dvd_right hit _
  have hb:p∣rhs m:=(dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 depth) _) _)
  have cp:c.Coprime q:=((by decide:Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨n,ok⟩:=solve cp (by dsimp [c,q];positivity) ha hb
  refine ⟨a,by omega,depth,n,?_⟩
  change lhs a m (v+3^h*n)≡rhs m [MOD 3^(m+25)]
  have mod:p*q=3^(m+25):=by dsimp [p,q];rw [←pow_add];congr 1;omega
  rw [vary,←mod]
  convert ok using 1 <;> dsimp [p,c] <;> rw [pow_add (3:ℕ) 156 h] <;> ring
theorem ray {a m v:ℕ} (depth:131≤ m) (fit:Fits a m v) (n:ℕ) :
    Fits a m (v+3^(m-131)*n) :=by
  unfold Fits
  rw [vary]
  apply (Nat.modEq_iff_exists_eq_add (Nat.le_add_right ..)).mpr _ |>.symm.trans fit
  refine ⟨2^(20+m+a)*n,?_⟩
  have idx:m+25=156+(m-131):=by clear * - m depth;omega
  have p : (3:ℕ)^(m+25)=3^156*3^(m-131) := (congrArg (fun z:ℕ=>(3:ℕ)^z) idx).trans (pow_add ..)
  rw [p];ring
#print axioms selection
#print axioms ray
end CollatzConjecture.WalletDenseTritGrid

namespace CollatzConjecture.WalletDenseTritUpper
open private oddRun from Collatz.Community.Ledger.WalletTernaryEscape
local notation "T" => shortcutStep
def C (n : ℕ) := 170422476850+61917364224*n
theorem initial (n:ℕ) : 2^20*(T^[20] (9*C n-1)+1)=3^15*C n+11650842 :=by
  have src:9*C n-1=1533802291649+2^20*(531441*n):=by unfold C;omega
  rw [src,shortcutIterate_add_pow,shortcutSlope_eq_three_pow]
  have first:T^[20] 1533802291649=2332092543641:=by decide +kernel
  have odds:shortcutOddCount 20 1533802291649=13:=by decide +kernel
  rw [first,odds];unfold C;ring

theorem upper {a m k V n : ℕ} (pos:0<V)
    (line : 3^(m+15)*C n+11650842*3^m=2^(20+m)*(2^a*(2^k*V-1)+1)) :
    T^[20+m+a+k] (9*C n-1)=3^k*V-1 :=by
  let x:=T^[20] (9*C n-1)
  let y:=2^k*V-1
  have normal : 3^m*(x+1)=2^m*(2^a*y+1) :=by
    apply mul_left_cancel₀ (by positivity : (2:ℕ)^20≠0)
    calc
      _=3^m*(2^20*(x+1)) :=by ring
      _=3^(m+15)*C n+11650842*3^m :=by rw [show 2^20*(x+1)=_ from initial n,pow_add];ring
      _=2^20*(2^m*(2^a*y+1)) := by rw [line,pow_add (2:ℕ) 20 m];ring
  have div:2^m∣3^m*(x+1):=⟨_,normal⟩
  have cop:Nat.Coprime (2^m) (3^m):=((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨u,hu⟩:=cop.dvd_of_dvd_mul_left div
  have positive : 0<u :=by
    by_contra! hz
    have zero : u=0 :=by omega
    rw [zero,Nat.mul_zero] at hu
    omega
  have eq:3^m*u=2^a*y+1:=by
    apply mul_left_cancel₀ (by positivity:(2:ℕ)^m≠0)
    calc
      _=3^m*(2^m*u):=by ring
      _=_:=by rw [←hu,normal]
  have first:T^[m] x=2^a*y:=by
    have xeq:x=2^m*u-1:=by omega
    rw [xeq,oddRun m u positive,eq];omega
  have fold : 20+m+a+k=k+(a+(m+20)):=by omega
  rw [fold,Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_add_apply]
  change T^[k] (T^[a] (T^[m] x))=_
  rw [first,WalletWholeWindow.halves];exact oddRun k V pos
#print axioms initial
#print axioms upper
end CollatzConjecture.WalletDenseTritUpper

namespace CollatzConjecture.WalletDenseTritDonor
open WalletWholeCalledExit (Y O B)
open WalletDenseTritGrid (Fits lhs rhs b chartWord)
open WalletDenseTritPower (D)
open WalletDenseTritUpper (C)
local notation "T" => shortcutStep
set_option exponentiation.threshold 1200

theorem value {v U V k:ℕ} (pos:0<V) (head:Y v+112=2^199*U)
    (shell:3^130*U=5+2^(k+1)*V) : D v=2^200*(2^k*V-1) :=by
  have physical : D v+7*2^199=3^130*(Y v+112) :=by unfold D Y;norm_num;ring
  have plus : 2^k*V-1+1=2^k*V :=Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by decide) _) pos)
  have twice:2^(k+1)*V=2*((2^k*V-1)+1):=by rw [plus,pow_succ];ring
  apply Nat.add_right_cancel (m:=7*2^199)
  calc
    _=3^130*(Y v+112) :=physical
    _=2^199*(3^130*U) := by rw [head];ring
    _=2^200*(2^k*V-1)+7*2^199 :=by
      rw [shell,twice]
      ring

theorem witness {a m v U V k:ℕ} (pos:0<V) (head:Y v+112=2^199*U)
    (shell:3^130*U=5+2^(k+1)*V) (fit:Fits a m v)
    (size:3^m*2332092543642≤2^m*(2^a*(2^k*V-1)+1)) :
    ∃ n,3^(m+15)*C n+11650842*3^m=2^(20+m)*(2^a*(2^k*V-1)+1) ∧
      T^[20+m+a+k] (9*C n-1)=3^k*V-1 :=by
  let X:=2^m*(2^a*(2^k*V-1)+1)
  let Z:=3^m*2332092543642
  have l:lhs a m v=2^220*X:=by unfold lhs X;rw [value pos head shell,pow_add];ring
  have r:rhs m=2^220*Z:=by unfold rhs Z chartWord b;ring
  change lhs a m v≡rhs m [MOD 3^(m+25)] at fit
  rw [l,r] at fit
  have cop:Nat.Coprime (3^(m+25)) (2^220):=((by decide:Nat.Coprime 3 2).pow_left _).pow_right _
  have rem:X≡Z [MOD 3^(m+25)] :=Nat.ModEq.cancel_left_of_coprime cop fit
  obtain ⟨n,eq⟩ := (Nat.modEq_iff_exists_eq_add size).mp rem.symm
  have line:3^(m+15)*C n+11650842*3^m=2^(20+m)*(2^a*(2^k*V-1)+1):=by
    calc
      _=2^20*(Z+3^(m+25)*n) :=by unfold C Z;simp only [pow_add];ring
      _=2^20*X:= congrArg (fun t:ℕ=>2^20*t) eq.symm
      _=_:=by unfold X;rw [pow_add];ring
  exact ⟨n,line,WalletDenseTritUpper.upper pos line⟩
#print axioms value
#print axioms witness
end CollatzConjecture.WalletDenseTritDonor

namespace CollatzConjecture.WalletDenseTritCost
open WalletWholeCalledExit (Y B O)
open WalletDenseTritUpper (C)
set_option exponentiation.threshold 1200
set_option maxRecDepth 5000

theorem scale (a:ℕ) : 2^(20+(2*a+256)+a)*25600<3^((2*a+256)+15) :=by
  have u:(2:ℕ)^(20+(2*a+256)+a)=2^276*8^a:=by
    rw [show 20+(2*a+256)+a=276+3*a by omega,pow_add,pow_mul];rfl
  have v:(3:ℕ)^((2*a+256)+15)=3^271*9^a:=by
    rw [show 2*a+256+15=271+2*a by omega,pow_add,pow_mul];rfl
  rw [u,v,show (2:ℕ)^276*8^a*25600=(2^276*25600)*8^a by ring]
  exact Nat.mul_lt_mul_of_lt_of_le (by decide +kernel) (Nat.pow_le_pow_left (by decide:8≤9) a) (by positivity)

theorem upper_bound {v U V k:ℕ} (head:Y v+112=2^199*U) (shell:3^130*U=5+2^(k+1)*V) :
    2^k*V<25600*B v :=by
  have real:2^199*(5+2^(k+1)*V)=3^130*(Y v+112):=by rw [head,←shell];ring
  have Ylt:Y v+112<100*B v:=by unfold B Y;omega
  have price : 2^199*(2^k*V)<2^199*(25600*B v) :=by
    calc
      _<2^199*(5+2^(k+1)*V):=by apply Nat.mul_lt_mul_of_pos_left _ (by positivity);rw [pow_succ,show (2:ℕ)^k*2*V=(2^k*V)*2 by ring];omega
      _=3^130*(Y v+112):=real
      _<3^130*(100*B v):=Nat.mul_lt_mul_of_pos_left Ylt (by positivity)
      _≤_:=by
        rw [show (3:ℕ)^130*(100*B v)=(3^130*100)*B v by ring,
          show (2:ℕ)^199*(25600*B v)=(2^199*25600)*B v by ring]
        exact Nat.mul_le_mul_right _ (by decide +kernel)
  exact Nat.lt_of_mul_lt_mul_left price

theorem small {a k n v U V:ℕ} (pos:0<V) (head:Y v+112=2^199*U)
    (shell:3^130*U=5+2^(k+1)*V)
    (line:3^((2*a+256)+15)*C n+11650842*3^(2*a+256)=
      2^(20+(2*a+256))*(2^a*(2^k*V-1)+1)) : C n<B v :=by
  let m:=2*a+256
  have base : 2^a*(2^k*V-1)+1≤2^a*(2^k*V) :=by
    have eq:2^k*V-1+1=2^k*V:=Nat.sub_add_cancel (Nat.mul_pos (by positivity) pos)
    calc
      _≤2^a*(2^k*V-1)+2^a:=Nat.add_le_add_left (Nat.one_le_pow a 2 (by decide)) _
      _=2^a*((2^k*V-1)+1):=by ring
      _=_:=congrArg (fun r:ℕ=>2^a*r) eq
  have less : 3^(m+15)*C n<3^(m+15)*B v:=by
    calc
      _≤2^(20+m)*(2^a*(2^k*V-1)+1):=(Nat.le_add_right _ _).trans_eq line 
      _≤2^(20+m)*(2^a*(2^k*V)):=Nat.mul_le_mul_left _ base
      _=2^(20+m+a)*(2^k*V):=by rw [pow_add (2:ℕ) (20+m) a];ring
      _<2^(20+m+a)*(25600*B v):=Nat.mul_lt_mul_of_pos_left (upper_bound head shell) (by positivity)
      _≤3^(m+15)*B v:=by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (scale a).le
  exact Nat.lt_of_mul_lt_mul_left less
#print axioms scale
#print axioms small
end CollatzConjecture.WalletDenseTritCost

namespace CollatzConjecture.WalletDenseTritNatural
open WalletWholeCalledExit (Y B O)
open WalletDenseTritUpper (C)
open WalletDenseTritGrid (Fits)
local notation "T" => shortcutStep
set_option exponentiation.threshold 1200
private theorem parameter {v U V k M:ℕ} (head:Y v+112=2^199*U) (shell:3^130*U=5+2^(k+1)*V)
    (large:2^199*(5+2^(k+1)*M)≤v) : M≤V :=by
  have phys:3^130*(Y v+112)=2^199*(5+2^(k+1)*V) :=by rw [head,←shell];ring
  have base:v≤Y v+112:=by unfold Y;omega
  have bound:=large.trans (base.trans (Nat.le_mul_of_pos_left _ (by positivity:0<(3:ℕ)^130)))
  rw [phys] at bound
  have high:=Nat.le_of_mul_le_mul_left bound (by positivity)
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left high) (by positivity)
theorem seeds (h v0 H:ℕ) : ∃ a≥H,156+h≤2*a+256 ∧ ∀ t bits suffix bound:ℕ,∃ v≥bound,v≡v0 [MOD 3^h] ∧
    ∃ U V n, Y v+112=2^199*U ∧ 3^130*U=5+2^(240+t)*V ∧ V≡suffix [MOD 2^bits] ∧
      0<C n ∧ C n<B v ∧ 0<V ∧
      3^((2*a+256)+15)*C n+11650842*3^(2*a+256)=2^(20+(2*a+256))*(2^a*(2^(239+t)*V-1)+1) ∧ T^[465+t] (9*O v-1)=T^[20+(2*a+256)+a+(239+t)] (9*C n-1) :=by
  obtain ⟨a,al,deep,z,fit⟩:=WalletDenseTritGrid.selection h v0 H
  let m:=2*a+256
  let c:=v0+3^h*z
  let M:=3^m*2332092543642+1
  refine ⟨a,al,deep,?_⟩
  intro t bits suffix bound
  let k:=239+t
  let Bnd:=2^199*(5+2^(k+1)*M)
  obtain ⟨v,large,modulo,U,V,head,shell,low⟩:=
    WalletMixedPhaseRealization.physical (k+1) bits suffix (m-131) c (c+bound+Bnd)
  have le:c≤v:=(Nat.le_add_right c bound).trans ((Nat.le_add_right _ _).trans large)
  obtain ⟨z',eq⟩:=(Nat.modEq_iff_exists_eq_add le).mp modulo.symm
  have mg : 131≤ m :=by dsimp [m];omega
  have grid : Fits a m v :=by
    rw [eq]
    exact WalletDenseTritGrid.ray mg fit z' 
  have vbig:=parameter head shell ((Nat.le_add_left Bnd _).trans large)
  have pos:0<V:=Nat.lt_of_lt_of_le (by dsimp [M];omega) vbig
  have big1:3^m*2332092543642≤V:=(Nat.le_succ _).trans vbig
  have largeX:3^m*2332092543642≤2^m*(2^a*(2^k*V-1)+1):=by
    have y : 0<2^k*V:=Nat.mul_pos (by positivity) pos
    calc
      _≤V:=big1
      _≤2^k*V:=Nat.le_mul_of_pos_left _ (by positivity)
      _=2^k*V-1+1:=(Nat.sub_add_cancel y).symm
      _≤2^a*(2^k*V-1)+1:=Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
      _≤_:=Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨n,line,upper⟩:=WalletDenseTritDonor.witness pos head shell grid largeX
  have small:=WalletDenseTritCost.small pos head shell line
  have clk:k+1=240+t:=by dsimp [k];omega
  rw [clk] at shell
  have owner:=(WalletStaticOwnerReference.owner head shell).2
  have eqUpper: T^[465+t] (9*O v-1)=3^k*V-1:=by change _=3^(239+t)*V-1;exact Nat.eq_sub_of_add_eq owner
  have dh:h≤ m-131:=by dsimp [m] at *;omega
  have newRes:v≡c [MOD 3^h]:=modulo.of_dvd (Nat.pow_dvd_pow 3 dh)
  have old:v0≡c [MOD 3^h]:=(Nat.modEq_iff_exists_eq_add (Nat.le_add_right _ _)).mpr ⟨z,rfl⟩
  have vb:bound≤v:=(Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans large)
  exact ⟨v,vb,newRes.trans old.symm,U,V,n,head,shell,low,Nat.lt_of_lt_of_le
    (by decide:0<170422476850) (Nat.le_add_right ..),small,pos,line,eqUpper.trans upper.symm⟩
theorem every (h v0 H:ℕ) : ∃ a≥H,∀ t bits suffix bound:ℕ,∃ v≥bound,v≡v0 [MOD 3^h] ∧
    ∃ U V n, Y v+112=2^199*U ∧ 3^130*U=5+2^(240+t)*V ∧ V≡suffix [MOD 2^bits] ∧
      0<C n ∧ C n<B v ∧ T^[465+t] (9*O v-1)=T^[20+(2*a+256)+a+(239+t)] (9*C n-1) :=by
  obtain ⟨a,al,_,all⟩:=seeds h v0 H
  refine ⟨a,al,?_⟩
  intro t bits suffix bound
  obtain ⟨v,vl,modulo,U,V,n,head,shell,low,pos,sm,_,_,hit⟩:=all t bits suffix bound
  exact ⟨v,vl,modulo,U,V,n,head,shell,low,pos,sm,hit⟩
#print axioms seeds
#print axioms every
end CollatzConjecture.WalletDenseTritNatural

namespace CollatzConjecture.WalletDenseTritTransport
open WalletWholeCalledExit (Y O)
open WalletDenseTritUpper (C)
set_option exponentiation.threshold 1200
def vStep (k bits s:ℕ) := 2^(200+k+bits)*3^s
def uStep (k bits s:ℕ) := 2^(k+1+bits)*3^(26+s)
def vOddStep (bits s:ℕ) := 2^bits*3^(156+s)
def nStep (a m k bits:ℕ) := 2^(a+m+k+bits)
theorem head {v U:ℕ} (base:Y v+112=2^199*U) (k bits s x:ℕ) :
    Y (v+vStep k bits s*x)+112=2^199*(U+uStep k bits s*x) :=by
  have c : Y (v+vStep k bits s*x)+112=(Y v+112)+3^26*vStep k bits s*x :=by unfold Y;ring
  rw [c,base];unfold vStep uStep;simp only [pow_add];ring
theorem shell {U V k:ℕ} (base:3^130*U=5+2^(k+1)*V) (bits s x:ℕ) :
    3^130*(U+uStep k bits s*x)=5+2^(k+1)*(V+vOddStep bits s*x) :=by
  rw [Nat.mul_add,base];unfold uStep vOddStep;simp only [pow_add];ring
theorem line {a m k V n:ℕ} (pos:0<V)
    (base:3^(m+15)*C n+11650842*3^m=2^(20+m)*(2^a*(2^k*V-1)+1))
    {s:ℕ} (phase:m=s+131) (bits x:ℕ) :
    3^(m+15)*C (n+nStep a m k bits*x)+11650842*3^m=
      2^(20+m)*(2^a*(2^k*(V+vOddStep bits s*x)-1)+1) :=by
  have sub:2^k*(V+vOddStep bits s*x)-1=(2^k*V-1)+2^k*(vOddStep bits s*x) :=by
    rw [Nat.mul_add];have h:0<2^k*V:=by positivity
    omega
  have adjust:C (n+nStep a m k bits*x)=C n+61917364224*nStep a m k bits*x:=by unfold C;ring
  calc
    _=(3^(m+15)*C n+11650842*3^m)+3^(m+15)*61917364224*nStep a m k bits*x :=by rw [adjust];ring
    _=_:=by rw [base,sub,phase];unfold nStep vOddStep;simp only [pow_add];ring
theorem owner_form (v k bits s x:ℕ) :
    O (v+vStep k bits s*x)=O v+2^(200+k+bits+26)*3^(s+7)*x :=by
  unfold O vStep;simp only [pow_add];ring
theorem donor_form (n a m k bits x:ℕ) :
    C (n+nStep a m k bits*x)=C n+2^(a+m+k+bits+20)*3^10*x :=by
  unfold C nStep;simp only [pow_add];ring
#print axioms head
#print axioms shell
#print axioms line
end CollatzConjecture.WalletDenseTritTransport
