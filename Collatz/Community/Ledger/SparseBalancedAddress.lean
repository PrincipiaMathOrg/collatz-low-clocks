import Collatz.Community.Ledger.SparseBalancedGate
import Collatz.Community.Ledger.SparseReverseClock
namespace CollatzConjecture.SparseBalancedAddress
open SparseReverseBlocks SparseBalancedGate
open SparseReverseClock (orbit rotation turn)
set_option maxRecDepth 35000
set_option maxHeartbeats 3000000

private theorem shifted {x : ℕ} (unit : ¬3∣x) (e : ℕ) :
    ∃ p, e+77≤p ∧ p<3*orbit e ∧ 3^(e+4) ∣ 2^p*x+1 := by
  obtain ⟨j,lt,h⟩:=turn unit e
  have big : e+1 ≤ 3^e := by
    clear h lt j
    induction e with
    | zero => decide
    | succ e ih => rw [pow_succ];omega
  refine ⟨j+2*orbit e,?_,by omega,?_⟩
  · unfold orbit;rw [pow_add];omega
  have rot : 2^(orbit e) ≡ 1 [MOD 3^(e+4)] := rotation (e+3)
  have r:=rot.pow 2
  rw [←pow_mul,mul_comm (orbit e),one_pow] at r
  have s:=((r.mul_left (2^j)).mul_right x).add_right 1
  rw [←pow_add,mul_one] at s
  exact (s.dvd_iff (dvd_refl _)).mpr h

private theorem digit (b s u : ℕ) :
    ∃ r, r<3^(u+5) ∧ ∀ i, ∃ v, b+2^s*(r+3^(u+5)*i)=3^u*tower v := by
  let m:=3^(u+5)
  have eqm : m=3^u*243 := by unfold m;rw [pow_add];rfl
  have pos : 0 < 3^u := by positivity
  have gt : 1 < m := by omega
  have cp : Nat.Coprime (2^s) m := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨y,_,hy⟩:=Nat.exists_mul_mod_eq_one_of_coprime cp gt
  let t:=m-b%m+3^u*17
  have ok : 2^s*y ≡ 1 [MOD m] := by unfold Nat.ModEq;rw [hy,Nat.mod_eq_of_lt gt]
  refine ⟨y*t%m,Nat.mod_lt _ (by omega),?_⟩
  intro i
  have a : y*t%m + m*i ≡ y*t [MOD m] := by unfold Nat.ModEq;rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
  have f:=a.mul_left (2^s)
  rw [←mul_assoc] at f
  have g:=(f.trans (ok.mul_right t)).add_left b
  rw [one_mul] at g
  have z : b+t=m*(b/m+1)+3^u*17 := by
    have := Nat.mod_add_div b m
    have := Nat.mod_lt b (by omega : 0 < m)
    unfold t;rw [Nat.mul_add,Nat.mul_one];omega
  let x:=b+2^s*(y*t%m+m*i)
  have h : x%m=3^u*17 := by
    change x%m=(b+t)%m at g
    rw [g,z,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega : 3^u*17 < m)]
  refine ⟨x/m,?_⟩
  change x=_
  have e:=Nat.mod_add_div x m;rw [h,eqm] at e
  unfold tower;rw [mul_add,←mul_assoc,eqm];exact e.symm

theorem refine_address {e a : ℕ} (sm : a<3^e) :
    ∃ p q r, e+77≤p ∧ p<3*orbit e ∧ p<q ∧ q≤2*p ∧ r<3^(q+3) ∧
      ∀ i, let k:=r+3^(q+3)*i
           k%3^e=a ∧ ∃ w v, Link k p q w v := by
  obtain ⟨p,lo,hi,b,hb⟩:=shifted (x:=X a) (by unfold X buyer;omega) e
  obtain ⟨q,gt,le,bal⟩:=SparseBalancedGate.choose p (by omega)
  let u:=q-(e+2)
  have z : q+2=e+4+u := by unfold u;omega
  have m : q+3=e+(u+5) := by unfold u;omega
  obtain ⟨r,lt,all⟩:=digit (2^q*b) (q+(p+4)) u
  refine ⟨p,q,a+3^e*r,lo,hi,gt,le,?_,?_⟩
  · calc
      _ < 3^e*(r+1) := by rw [mul_add,mul_one];omega
      _ ≤ 3^e*3^(u+5) := Nat.mul_le_mul_left _ lt
      _ = _ := by rw [←pow_add,m]
  intro i
  let n:=r+3^(u+5)*i
  have eq : a+3^e*r+3^(q+3)*i=a+3^e*n := by unfold n;rw [m,pow_add];ring
  dsimp only
  rw [eq]
  refine ⟨by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm],?_⟩
  obtain ⟨v,hv⟩:=all i
  let y:=b+2^(p+4)*n
  have prod : 2^q*y=3^u*tower v := by
    unfold y;rw [mul_add,←mul_assoc,←pow_add];exact hv
  have cp : Nat.Coprime (3^u) (2^q) := ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have dv : 3^u∣y := cp.dvd_of_dvd_mul_left ⟨tower v,prod⟩
  obtain ⟨w,hw⟩:=dv
  refine ⟨w,v,by omega,bal,?_,?_⟩
  · rw [z,pow_add,mul_assoc,←hw]
    have form : X (a+3^e*n)=X a+1296*(3^e*n) := by unfold X buyer;omega
    rw [form]
    unfold y
    rw [pow_add (2:ℕ) p,pow_add (3:ℕ) e]
    rw [pow_add] at hb
    linear_combination -hb
  rw [hw,←mul_assoc,mul_comm (2^q),mul_assoc] at prod
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^u) prod

#print axioms refine_address
end CollatzConjecture.SparseBalancedAddress
