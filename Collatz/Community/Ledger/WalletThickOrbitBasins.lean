import Collatz.Community.Ledger.WalletTernaryPower
import Collatz.Community.Ledger.WalletWholeWindow
namespace CollatzConjecture.WalletThickOrbitBasins
open WalletWholeWindow
def FirstAt (n b j : ℕ) := T^[j] n=b ∧ ∀ i<j,b<T^[i] n

theorem block (b : ℕ) (unit : ¬3∣b) (L d s H : ℕ) :
    ∃ t j, H≤t ∧ H≤j ∧ t ≡ s [MOD 2^d] ∧ ∀ i≤L,FirstAt (t+i) b j :=by
  have bp : 0<b :=by
    by_contra! h
    obtain rfl : b=0 :=by omega
    exact unit (dvd_zero _)
  obtain ⟨f,r,fd,pre,join⟩:=WalletWholeWindow.extend L d s
  let A:=T^[f] r
  let k:=shortcutOddCount f r
  have au : k=0 ∨ ¬3∣A :=by
    by_cases h : 3∣A
    · exact Or.inl (WalletWholeWindow.endpoint f r h).2
    · exact Or.inr h
  let Z:=H+2^f*b+1
  obtain ⟨e,hu,eq⟩:=WalletTernaryPower.scaled k A b (A+3^k*Z+H) au unit
  have amp : A+3^k*Z ≤ 2^e*b :=by
    have v : e<2^e :=Nat.lt_two_pow_self
    have w:=Nat.le_mul_of_pos_right (2^e) bp
    omega
  have a0 : A≤2^e*b :=by omega
  obtain ⟨u,res⟩:=(Nat.modEq_iff_dvd' a0).mp eq.symm
  have endval : A+3^k*u=2^e*b :=by omega
  have zu : Z≤u := Nat.le_of_mul_le_mul_left (show 3^k*Z≤3^k*u by omega) (by positivity : 0<3^k)
  let t:=r+2^f*u
  have ut : u≤t :=by have:=Nat.le_mul_of_pos_left u (Nat.two_pow_pos f);dsimp [t];omega
  have addr : t ≡ r [MOD 2^d] :=by
    apply ((Nat.modEq_iff_dvd' (show r≤t by dsimp [t];omega)).mpr _).symm
    simpa [t] using dvd_mul_of_dvd_left (pow_dvd_pow 2 fd) u
  have pay : T^[f] t=2^e*b :=by
    simpa [A,k,t,T,shortcutIterate_add_pow,shortcutSlope_eq_three_pow] using endval
  refine ⟨t,e+f,by dsimp [Z] at zu;omega,by omega,addr.trans pre,?_⟩
  intro i inside
  have atf : T^[f] (t+i)=2^e*b :=(join i inside u).trans pay
  refine ⟨?_,?_⟩
  · rw [Function.iterate_add_apply,atf,WalletWholeWindow.halves]
  intro z short
  by_cases before : z<f
  · by_contra! small
    have p : 2^z≤2^f :=Nat.pow_le_pow_right (by decide) before.le
    have h:=(WalletWholeWindow.lower (t+i) z).trans (Nat.mul_le_mul p small)
    dsimp [Z] at zu;omega
  obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le (show f≤z by omega)
  rw [Nat.add_comm f l,Function.iterate_add_apply,atf]
  by_contra! small
  have less : 2^l<2^e :=Nat.pow_lt_pow_right (by decide) (by omega)
  have h:=(WalletWholeWindow.lower (2^e*b) l).trans (Nat.mul_le_mul_left _ small)
  exact (Nat.mul_lt_mul_of_pos_right less bp).not_ge h

theorem one (L d s H : ℕ) :
    ∃ t j, H≤t ∧ H≤j ∧ t ≡ s [MOD 2^d] ∧ ∀ i≤L,FirstAt (t+i) 1 j :=
  block 1 (by decide) L d s H

theorem component (x : ℕ) (pos : 0<x) (L d s H : ℕ) :
    ∃ t j k, H≤t ∧ H≤j ∧ t ≡ s [MOD 2^d] ∧ ∀ i≤L,T^[j] (t+i)=T^[k] x :=by
  obtain ⟨k,v,odd,eq⟩:=Nat.exists_eq_two_pow_mul_odd pos.ne'
  have vn : ¬Even v :=Nat.not_even_iff_odd.mpr odd
  have addr : x=2^k*v :=eq
  have step : T^[1+k] x=T v :=by rw [addr,Function.iterate_add_apply,WalletWholeWindow.halves];rfl
  have unit : ¬3∣T v :=by
    rw [T,shortcutStep,if_neg vn]
    rw [Nat.even_iff] at vn
    rintro ⟨m,eq⟩
    omega
  obtain ⟨t,j,tb,jb,phase,hit⟩:=block _ unit L d s H
  exact ⟨t,j,1+k,tb,jb,phase,fun i hi=>(hit i hi).1.trans step.symm⟩
theorem offset (t m s : ℕ) (mp : 0 < m) :
    ∃ v≤2*m,t+v ≡ s [MOD m] :=by
  let v:=m-t%m+s%m
  have tm:=Nat.mod_lt t mp
  have sm:=Nat.mod_lt s mp
  have rep:=Nat.mod_add_div t m
  refine ⟨v,by dsimp [v];omega,?_⟩
  have split : t+v=m*(t/m+1)+s%m :=by dsimp [v];rw [Nat.mul_add,Nat.mul_one];omega
  rw [split];simp [Nat.ModEq,Nat.add_mod]

theorem block_mod (b : ℕ) (unit : ¬3∣b) (L m s H : ℕ) (mp : 0 < m) :
    ∃ t j,H≤t ∧ H≤j ∧ t ≡ s [MOD m] ∧ ∀ i≤L,FirstAt (t+i) b j :=by
  obtain ⟨t,j,tb,jb,_,win⟩:=block b unit (L+2*m) 0 0 H
  obtain ⟨v,vs,addr⟩:=offset t m s mp
  refine ⟨t+v,j,by omega,jb,addr,?_⟩
  intro i hi
  simpa [Nat.add_assoc] using win (v+i) (by omega)

#print axioms block_mod
#print axioms block
#print axioms one
#print axioms component
end CollatzConjecture.WalletThickOrbitBasins
