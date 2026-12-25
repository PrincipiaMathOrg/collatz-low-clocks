import Collatz.Community.Ledger.WalletRationalScreen
namespace CollatzConjecture.WalletTernaryBasin
open WalletRationalGerm (T Jet atQ)
def F (d n : ℤ) := if n%2=0 then n/2 else (3*n+d)/2
def Zero (d n : ℤ) :=∃ j,(F d)^[j] n=0

theorem jet (d : ℤ) (q : Jet) : (T d q).1=F d q.1 :=by unfold T F;split <;> rfl
theorem persistent (d n : ℤ) : Zero d n ↔ Zero d (F d n) :=by
  constructor
  · rintro ⟨j,h⟩;cases j with
    | zero=>change n=0 at h;subst n;exact ⟨0,by simp [F]⟩
    | succ j=>exact ⟨j,by rwa [Function.iterate_succ_apply] at h⟩
  · rintro ⟨j,h⟩;exact ⟨j+1,by rwa [Function.iterate_succ_apply]⟩

theorem scale {u d : ℤ} (odd : u%2=1) (dodd : d%2=1) (n : ℤ) :
    F (u*d) (u*n)=u*F d n :=by
  have parity : (u*n)%2=n%2 :=by rw [Int.mul_emod,odd,one_mul,Int.emod_emod]
  unfold F;rw [parity];split
  · rename_i hn
    have even : u*n=2*(u*(n/2)) :=by
      calc _=u*(2*(n/2)) :=congrArg (u*·) (by omega)
           _=_ :=by ring
    rw [even];simp
  · rename_i hn
    have half : 3*n+d=2*((3*n+d)/2) :=by omega
    have eq : 3*(u*n)+u*d=2*(u*((3*n+d)/2)) :=by
      calc _=u*(3*n+d) :=by ring
           _=u*(2*((3*n+d)/2)) :=congrArg (u*·) half
           _=_ :=by ring
    rw [eq];simp

private theorem scale_iter {u d : ℤ} (odd : u%2=1) (dodd : d%2=1) (j : ℕ) (n : ℤ) :
    (F (u*d))^[j] (u*n)=u*(F d)^[j] n :=by
  induction j generalizing n with
  | zero=>rfl
  | succ j ih=>rw [Function.iterate_succ_apply,scale odd dodd,ih,Function.iterate_succ_apply]

private theorem nonzero {n : ℤ} (h : n≠0) : F 1 n≠0 :=by
  unfold F;split <;> omega
theorem multiple {d n : ℤ} (odd : d%2=1) (nz : n≠0) : ¬Zero d (d*n) :=by
  rintro ⟨j,hit⟩
  have no (k : ℕ) : (F 1)^[k] n≠0 :=by
    induction k with
    | zero=>exact nz
    | succ k ih=>rw [Function.iterate_succ_apply'];exact nonzero ih
  have eq:=scale_iter (u:=d) (d:=1) odd (by decide) j n
  rw [mul_one] at eq;rw [eq] at hit
  rcases mul_eq_zero.mp hit with h|h
  · omega
  · exact no _ h

theorem zero_jet (d : ℤ) (q : Jet) : Zero d q.1 ↔ Zero d (T d q).1 :=by
  rw [jet];exact persistent d q.1

private theorem enter {d n : ℤ} (nz : n≠0) : ∃ j m,(F d)^[j] n=m ∧ m%2=1 :=by
  induction n using (measure fun n:ℤ=>n.natAbs).wf.induction with
  | h n ih=>
    by_cases even:n%2=0
    · have less:(n/2).natAbs<n.natAbs :=by omega
      have h : n/2≠0 :=by omega
      obtain ⟨j,m,r,e⟩:=ih _ less h
      exact ⟨j+1,m,by simpa [Function.iterate_succ_apply,F,even] using r,e⟩
    · exact ⟨0,n,rfl,by omega⟩

theorem clears (k : ℕ) (n : ℤ) : ∃ j m,(F (3^k))^[j] n=3^k*m :=by
  induction k generalizing n with
  | zero=>exact ⟨0,n,by simp⟩
  | succ k ih=>
    by_cases zero:n=0
    · exact ⟨0,0,by simpa using zero⟩
    have odd : (3:ℤ)^k%2=1 :=by
      clear ih
      induction k with
      | zero=>decide
      | succ j prior=>rw [pow_succ,Int.mul_emod,prior];decide
    obtain ⟨j,m,first,mo⟩:=enter (d:=3^(k+1)) zero
    let a:=(m+3^k)/2
    have half:m+3^k=2*a :=by dsimp [a];omega
    have eq : F (3^(k+1)) m=3*a :=by
      unfold F;rw [mo];simp only [show (1:ℤ)≠0 by decide,if_neg,pow_succ']
      have e : 3*m+3*3^k=2*(3*a) :=by linear_combination 3*half
      rw [e];simp
    obtain ⟨l,b,last⟩:=ih a
    refine ⟨l+(j+1),b,?_⟩
    rw [Function.iterate_add_apply,Function.iterate_succ_apply',first,eq,pow_succ',scale_iter (by decide) odd,last]
    ring
#print axioms clears
#print axioms multiple
#print axioms zero_jet
end CollatzConjecture.WalletTernaryBasin
