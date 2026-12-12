import Collatz.Community.Ledger.SparseLinearGate
namespace CollatzConjecture.SparseLinearAddress
open SparseReverseBlocks SparseLinearGate SparseLinearClock SparseLinearPath
set_option maxRecDepth 35000
set_option maxHeartbeats 3000000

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

def cost (e q : ℕ) := e+(q+7)
def span (e q : ℕ) := length (e+4)+4+q

theorem bounds {e q : ℕ} (c : Clock (e+4) q) :
    cost e q≤7*e+110 ∧ span e q≤11*e+173 := by
  have :=c.cap;unfold cost span length;omega

theorem refine_address {e a q : ℕ} (c : Clock (e+4) q) (sm : a<3^e) :
    ∃ A v, A<3^cost e q ∧ ∀ j, let k:=A+3^cost e q*j
        k%3^e=a ∧ ∃ z w, Link k (e+4) q z w (v+2^span e q*j) := by
  obtain ⟨y,core⟩:=padded a e
  let p:=length (e+4)+4
  obtain ⟨r,lt,all⟩:=digit (2^q*(y+1)) (q+p) (q+2)
  obtain ⟨v,base⟩:=all 0
  rw [mul_zero,add_zero,pow_add (2:ℕ) q,mul_assoc,←mul_add] at base
  let z:=y+2^p*r
  have prod : 2^q*(z+1)=3^(q+2)*tower v := by
    unfold z;rw [add_right_comm];exact base
  have cp : Nat.Coprime (3^(q+2)) (2^q) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  obtain ⟨w,hw⟩:=cp.dvd_of_dvd_mul_left (show 3^(q+2)∣2^q*(z+1) from ⟨_,prod⟩)
  rw [hw,←mul_assoc,mul_comm (2^q),mul_assoc] at prod
  have ebin:=Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^(q+2)) prod
  refine ⟨a+3^e*r,v,?_,?_⟩
  · calc
      _ < 3^e*(r+1) := by rw [mul_add,mul_one];omega
      _ ≤ 3^e*3^(q+7) := Nat.mul_le_mul_left _ lt
      _ = _ := by rw [←pow_add];rfl
  intro j
  dsimp only
  let n:=r+3^(q+7)*j
  have form : a+3^e*r+3^cost e q*j=a+3^e*n := by unfold cost n;rw [pow_add];ring
  rw [form]
  refine ⟨by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm],_,
      w+2^p*243*j,c,core n,?_,?_⟩
  · change 3^(q+2)*(w+2^p*243*j)=y+2^p*n+1
    rw [mul_add,←hw]
    unfold z n
    rw [show q+7=q+2+5 by omega,pow_add (3:ℕ) (q+2)];ring
  · rw [mul_add,ebin,show span e q=p+q by rfl,pow_add (2:ℕ) p]
    unfold tower;ring

#print axioms bounds
#print axioms refine_address
end CollatzConjecture.SparseLinearAddress
