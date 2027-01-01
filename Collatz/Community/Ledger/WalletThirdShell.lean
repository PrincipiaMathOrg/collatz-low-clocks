import Collatz.Community.Ledger.WalletPumpPortfolioCore
namespace CollatzConjecture.WalletThirdShell
open WalletPortPumpWords (Seed valid base rhs licensed)
open WalletPortPumpPrice (priced)
def row (b:Bool):WalletCriticalSampleCheck.Row:=if b then .r40 else .r29
open WalletChartNaturalPorts (slope)
open WalletCriticalSampleCheck (Row axis S)
open WalletChartNaturalPrice (W D)
open WalletLadderWords (C up)
open WalletPumpedContacts (clock value)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
def v (b:Bool):ℕ:=if b then 1405900541955 else 14810108835279
def threshold (b:Bool):ℕ:=if b then 112 else 120
def J (b:Bool):ℕ:=if b then 40 else 43
def q (i:Bool):ℕ:=if i then 93331 else 13241
def seed:Bool→Bool→Seed
  | false,false=>⟨5126635665296,123,43,true,⟨58,13,10796569340918391⟩,⟨45,26,4936702945093⟩⟩
  | false,true=>⟨36155142629306,129,43,true,⟨60,13,10796569340918391⟩,⟨47,26,4936702945093⟩⟩
  | true,false=>⟨5126635665296,123,40,false,⟨58,15,3074704485255585⟩,⟨45,23,1405900541955⟩⟩
  | true,true=>⟨36155142629306,129,40,false,⟨60,15,3074704485255585⟩,⟨47,23,1405900541955⟩⟩
def m₀:Bool→Bool→ℕ
  | false,false=>50
  | false,true=>48
  | true,false=>43
  | true,true=>41
def U (b:Bool) (R:ℕ):ℕ:=v b+2^(J b)*R
theorem valid_seed (b i:Bool):valid (row b) (seed b i)=true:=by cases b <;> cases i <;> decide +kernel
theorem base_seed (b i:Bool):base (seed b i)=3^18*q i:=by cases b <;> cases i <;> decide
theorem coefficients (b i:Bool):let a:=seed b i; 3^(m₀ b i+a.lo.h+a.lo.g)*3^18=slope (row b) a.b*3^(threshold b):=by cases b <;> cases i <;> decide +kernel
theorem rhs_at (b i:Bool) (R:ℕ):let a:=seed b i;rhs a.J a.lo (slope (row b) a.b) R=slope (row b) a.b*U b R:=by
  have lin : let a:=seed b i; 3^a.lo.g*a.lo.w = slope (row b) a.b*v b ∧ a.J=J b :=by cases b <;> cases i <;> decide +kernel
  dsimp only at lin ⊢;unfold rhs U;rw [lin.1,lin.2];ring
theorem base_fit (b i:Bool):priced (row b) (seed b i) (m₀ b i) 7:=by cases b <;> cases i <;> unfold priced <;> decide +kernel
theorem dgap (b:Bool):(seed b true).d+m₀ b true=(seed b false).d+m₀ b false+4:=by cases b <;> decide
theorem large (b i:Bool):q i≤2^((seed b i).d+m₀ b i):=by cases b <;> cases i <;> decide +kernel

theorem select_digit (b:Bool) (H u:ℕ) (unit:¬3∣u):
    ∃i:Bool,∃n:ℕ,3*n+q i=2^((seed b i).d+m₀ b i+H)*u :=by
  let b₀:=2^((seed b false).d+m₀ b false+H)*u
  have notdiv:¬3∣b₀:=by
    intro h
    exact unit (((by decide:Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left h)
  have rem:b₀%3=1 ∨ b₀%3=2:=by
    have bad:b₀%3≠0:=fun h=>notdiv (Nat.dvd_of_mod_eq_zero h)
    omega
  have hs(i:Bool):q i≤2^((seed b i).d+m₀ b i+H)*u:=by
    have up : 1≤u:=by
      by_contra! no
      have eq:u=0:=by omega
      exact unit (eq ▸ dvd_zero _)
    simpa [pow_add,Nat.mul_assoc] using Nat.mul_le_mul (large b i) (show 1≤2^H*u from (by positivity:0<2^H*u))
  have mult:2^((seed b true).d+m₀ b true+H)*u=16*b₀:=by dsimp [b₀];rw [dgap];ring
  rcases rem with one|two
  · refine ⟨true,(16*b₀-q true)/3,?_⟩
    have bound:=hs true;rw [mult] at bound ⊢;change 93331≤16*b₀ at bound
    change 3*((16*b₀-93331)/3)+93331=16*b₀
    omega
  · refine ⟨false,(b₀-q false)/3,?_⟩
    have bound:=hs false;change 13241≤b₀ at bound
    change 3*((b₀-13241)/3)+13241=b₀;omega

theorem at_shell (b i:Bool) (H R u n:ℕ)
    (value:U b R=3^(threshold b+H)*u)
    (digit:3*n+q i=2^((seed b i).d+m₀ b i+H)*u) :
    licensed (row b) (seed b i) (m₀ b i+H) R (n:ℤ) :=by
  let a:=seed b i
  have src:3^19*n+base a=3^18*(2^(a.d+m₀ b i+H)*u):=by
    rw [base_seed,←digit];ring
  have coef:=coefficients b i
  change 3^(m₀ b i+a.lo.h+a.lo.g)*3^18=slope (row b) a.b*3^(threshold b) at coef
  have nat:3^(m₀ b i+H+a.lo.h+a.lo.g)*(3^19*n+base a) =
      2^(a.d+(m₀ b i+H))*rhs a.J a.lo (slope (row b) a.b) R :=by
    rw [src,rhs_at,value]
    calc
      _=(3^(m₀ b i+a.lo.h+a.lo.g)*3^18)*(3^H*2^(a.d+m₀ b i+H)*u):=by ring
      _=_:=by rw [coef];ring
  unfold licensed;exact_mod_cast nat

theorem more (b i:Bool) (g l:ℕ):
    priced (row b) (seed b i) (m₀ b i+(2*g+l)) (7+g):=by
  have pw:2^g*2^(2*g+l)≤3^(2*g+l):=by
    calc
      _=8^g*2^l:=by rw [pow_add,pow_mul,←Nat.mul_assoc,←mul_pow];rfl
      _≤9^g*3^l:=Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
      _=_:=by rw [pow_add,pow_mul];rfl
  have base:=base_fit b i;unfold priced at base ⊢
  let a:=seed b i
  calc
    _=(2^7*D*2^(a.d+m₀ b i+a.J)*slope (row b) a.b)*(2^g*2^(2*g+l)):=by dsimp [a];ring
    _≤(2^7*D*2^(a.d+m₀ b i+a.J)*slope (row b) a.b)*3^(2*g+l):=Nat.mul_le_mul_left _ pw
    _<(W*S (row b)*3^19*3^(m₀ b i)*WalletPortPumpWords.A a.lo)*3^(2*g+l):=Nat.mul_lt_mul_of_pos_right base (by positivity)
    _=_:=by dsimp [a];ring

theorem whole (b:Bool) (g R:ℕ) (hit:3^(threshold b+2*g) ∣ U b R):
    ∃i:Bool,∃l n:ℕ,2^(7+g)*C n<W*axis (row b) R ∧
      (let a:=seed b i;let j:=20+(a.d+(m₀ b i+(2*g+l))+a.J)
       shortcutStep^[j] (C n)=shortcutStep^[clock (row b)] (value a.b (axis (row b) R)) ∧
       shortcutStep^[j] (up (C n))=shortcutStep^[clock (row b)] (value (!a.b) (axis (row b) R))) :=by
  obtain ⟨w,hw⟩:=hit
  have pos:0<U b R:=by
    have vpos:0<v b:=by cases b <;> decide
    unfold U;omega
  have wp:w≠0:=by rintro rfl;simp at hw;omega
  obtain ⟨l,u,unit,form⟩:=Nat.exists_eq_pow_mul_and_not_dvd wp 3 (by decide)
  have val:U b R=3^(threshold b+(2*g+l))*u:=by rw [hw,form];ring
  obtain ⟨i,n,reg⟩:=select_digit b (2*g+l) u unit
  obtain ⟨out,eq,win,lo,hi⟩:=WalletPortPumpPrice.all_members (valid_seed b i) (at_shell b i _ R u n val reg)
    (more b i g l) (by omega)
  exact ⟨i,l,out,win,lo,hi⟩

#print axioms whole
end CollatzConjecture.WalletThirdShell
