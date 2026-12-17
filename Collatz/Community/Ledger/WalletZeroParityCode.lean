import Collatz.Community.Ledger.WalletTernaryBasin
namespace CollatzConjecture.WalletZeroParityCode
open WalletTernaryBasin (F Zero persistent)
open private scale_iter from Collatz.Community.Ledger.WalletTernaryBasin

theorem odd3 (k : ℕ) : (3:ℤ)^k%2=1 :=by
  induction k with
  | zero=>decide
  | succ k ih=>rw [pow_succ,Int.mul_emod,ih];decide

private theorem at_time (d n : ℤ) (j : ℕ) : Zero d n ↔ Zero d ((F d)^[j] n) :=by
  induction j with
  | zero=>rfl
  | succ j ih=>rw [Function.iterate_succ_apply'];exact ih.trans (persistent ..)

private theorem strip {n : ℤ} (nz : n≠0) : ∃ e : ℕ,∃ m : ℤ,n=2^e*m ∧ m%2=1 :=by
  induction n using (measure fun n:ℤ=>n.natAbs).wf.induction with
  | h n ih=>
    by_cases even:n%2=0
    · obtain ⟨e,m,r,odd⟩:=ih (n/2) (show (n/2).natAbs<n.natAbs by omega) (show n/2≠0 by omega)
      refine ⟨e+1,m,?_,odd⟩
      calc n=2*(n/2):=by omega
           _=2*(2^e*m):=congrArg (2*·) r
           _=2^(e+1)*m:=by ring
    · exact ⟨0,n,by simp,by omega⟩

private theorem halves (d n : ℤ) (e : ℕ) : (F d)^[e] (2^e*n)=n :=by
  induction e with
  | zero=>simp
  | succ e ih=>
    rw [Function.iterate_succ_apply,pow_succ',mul_assoc]
    have half (m : ℤ) : F d (2*m)=m :=by simp [F]
    rw [half,ih]

theorem one_digit (k e : ℕ) (m : ℤ) :
    Zero (3^(k+1)) (2^e*(2*m-3^k)) ↔ Zero (3^k) m :=by
  have power:=(odd3 k)
  have go : F (3^(k+1)) (2*m-3^k)=3*m :=by
    unfold F;rw [if_neg (show (2*m-3^k)%2≠0 by omega),pow_succ']
    have eq : 3*(2*m-3^k)+3*3^k=2*(3*m) :=by ring
    rw [eq];simp
  rw [at_time _ _ e,halves,persistent,go,pow_succ']
  constructor
  · rintro ⟨j,hit⟩;rw [scale_iter (by decide) power] at hit
    exact ⟨j,by omega⟩
  · rintro ⟨j,hit⟩;exact ⟨j,by rw [scale_iter (by decide) power,hit,mul_zero]⟩

def magnitude : ℕ→List ℕ→ℤ
  | _,[]=>0
  | 0,_::_=>0
  | k+1,e::rest=>2^e*(3^k+2*magnitude k rest)

theorem exactly (k : ℕ) (n : ℤ) :
    Zero (3^k) n ↔ ∃ digits : List ℕ,digits.length≤k ∧ n= -magnitude k digits :=by
  induction k generalizing n with
  | zero=>
    constructor
    · intro yes
      have eq:n=0 :=by
        by_contra h
        apply WalletTernaryBasin.multiple (d:=1) (by decide) h
        simpa using yes
      exact ⟨[],by simp,by simpa [magnitude] using eq⟩
    · rintro ⟨l,len,eq⟩;have emp:l=[]:=List.length_eq_zero_iff.mp (by omega)
      subst l;subst n;exact ⟨0,by simp [magnitude]⟩
  | succ k ih=>
    constructor
    · intro yes
      by_cases zero:n=0
      · exact ⟨[],by simp,by simpa [magnitude] using zero⟩
      obtain ⟨e,m,oddpart,bit⟩:=strip zero
      let y:=(m+3^k)/2
      have relation:m=2*y-3^k :=by have power:=odd3 k;dsimp [y];omega
      have eq:n=2^e*(2*y-3^k) :=oddpart.trans (congrArg (2^e*·) relation)
      rw [eq,one_digit] at yes
      obtain ⟨l,le,h⟩:=(ih y).mp yes
      refine ⟨e::l,by simpa using le,?_⟩
      rw [eq,h];simp only [magnitude];ring
    · rintro ⟨l,le,eq⟩
      cases l with
      | nil=>subst n;exact ⟨0,by simp [magnitude]⟩
      | cons e l=>
        have paid:= (ih (-magnitude k l)).mpr ⟨l,by simpa using le,rfl⟩
        apply (show n=2^e*(2*(-magnitude k l)-3^k) from by rw [eq];simp only [magnitude];ring) ▸ (one_digit k e _).mpr paid
#print axioms one_digit
#print axioms exactly
end CollatzConjecture.WalletZeroParityCode
