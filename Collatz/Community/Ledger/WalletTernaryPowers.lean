import Collatz.Community.Ledger.WalletPairedAll
namespace CollatzConjecture.WalletTernaryPowers
local notation "T" =>shortcutStep
private theorem lap (k : ℕ) : ∃ c : ℤ,(4:ℤ)^(3^k)=1+3^(k+1)*(1+3*c) :=by
  induction k with
  | zero=>exact ⟨0,by decide⟩
  | succ k ih=>
    obtain ⟨c,h⟩:=ih
    use c+3^k*(1+3*c)^2+(3^k)^2*(1+3*c)^3
    rw [show (3:ℕ)^(k+1)=3^k*3 by rw [pow_succ],pow_mul,h]
    ring_nf
private theorem bump {t z : ℤ} {e k : ℕ} (eq : (2:ℤ)^e=t+3^(k+1)*z) :
    ∃ w : ℤ,(2:ℤ)^(e+2*3^k)=t+3^(k+1)*(z+t+3*w) :=by
  obtain ⟨c,h⟩:=lap k
  use t*c+3^k*z*(1+3*c)
  rw [pow_add,pow_mul,show (2:ℤ)^2=4 by decide,h,eq];ring_nf
private theorem raise {t z : ℤ} {e k : ℕ} (div : z%3=0) (eq : (2:ℤ)^e=t+3^(k+1)*z) :
    ∃ e : ℕ,∃ w : ℤ,(2:ℤ)^e=t+3^(k+2)*w :=by
  refine ⟨e,z/3,?_⟩
  have zz : z=3*(z/3):=by omega
  calc
    (2:ℤ)^e=t+3^(k+1)*z:=eq
    _=t+3^(k+1)*(3*(z/3)):=congrArg (fun w : ℤ=>t+3^(k+1)*w) zz
    _=_:=by rw [show k+2=(k+1)+1 by omega,pow_succ];ring
theorem residue (t : ℤ) (unit : t%3≠0) (k : ℕ) :
    ∃ e : ℕ,∃ z : ℤ,(2:ℤ)^e=t+3^(k+1)*z :=by
  induction k with
  | zero=>
    by_cases q : t%3=1
    · exact ⟨0,(1-t)/3,by norm_num;omega⟩
    · exact ⟨1,(2-t)/3,by norm_num;omega⟩
  | succ k ih=>
    obtain ⟨e,z,eq⟩:=ih
    by_cases a : z%3=0
    · exact raise a eq
    obtain ⟨w,first⟩:=bump eq
    by_cases b : (z+t+3*w)%3=0
    · exact raise b first
    obtain ⟨v,second⟩:=bump first
    have done : (z+t+3*w+t+3*v)%3=0 :=by
      clear first second eq
      have tu : t%3=1 ∨ t%3=2 :=by omega
      have zu : z%3=1 ∨ z%3=2 :=by omega
      rcases tu with tu|tu <;> rcases zu with zu|zu <;> omega
    exact raise done second

/-- A full residue class in the units modulo a power of three contains
arbitrarily large powers of two. -/
theorem large (t k N : ℕ) (unit : t%3≠0) :
    ∃ e n : ℕ,N≤n ∧ t+3^k*n=2^e :=by
  have u : (t:ℤ)%3≠0 :=by exact_mod_cast unit
  obtain ⟨e,z,eq⟩:=residue t u k
  obtain ⟨c,lapEq⟩:=lap k
  let m:=t+3^k*N+1
  let E:=e+(2*3^k)*m
  have modE : (2:ℤ)^E≡t [ZMOD 3^k] :=by
    have l : (2:ℤ)^(2*3^k)≡1 [ZMOD 3^k] :=by
      rw [pow_mul,show (2:ℤ)^2=4 by decide,lapEq,Int.modEq_iff_dvd]
      refine ⟨-3*(1+3*c),?_⟩;rw [pow_succ];ring
    have base : (2:ℤ)^e≡t [ZMOD 3^k] :=by
      rw [eq,Int.modEq_iff_dvd];refine ⟨-3*z,?_⟩;rw [pow_succ];ring
    have both:=base.mul (l.pow m)
    simpa only [E,pow_add,pow_mul,one_pow,mul_one] using both
  have cmp : t+3^k*N≤2^E :=by
    have pk : 0<3^k:=by positivity
    have t1 : m≤(2*3^k)*m:=Nat.le_mul_of_pos_left _ (by positivity)
    exact (show t+3^k*N≤E by unfold m at t1;unfold E m;omega).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨w,hw⟩:=Int.modEq_iff_dvd.mp modE.symm
  have hz : (0:ℤ)≤w :=by
    by_contra! neg
    have negval : (3:ℤ)^k*w<0:=mul_neg_of_pos_of_neg (by positivity) neg
    have natle : t≤2^E:=by omega
    exact (by exact_mod_cast natle : (t:ℤ)≤(2:ℤ)^E).not_gt (by omega)
  let n:=w.toNat
  have cast : (n:ℤ)=w:=Int.toNat_of_nonneg hz
  have val : t+3^k*n=2^E :=by
    exact_mod_cast (show (t:ℤ)+3^k*(n:ℤ)=2^E by rw [cast];omega)
  have step : 3^k*N≤3^k*n:=by omega
  exact ⟨E,n,Nat.le_of_mul_le_mul_left step (by positivity),val⟩

private theorem sink (e : ℕ) : T^[e] (2^e)=1 :=by
  induction e with
  | zero=>rfl
  | succ e ih=>
    rw [Function.iterate_succ_apply,pow_succ]
    simpa [shortcutStep,Nat.even_iff] using ih

/-- The possible nonunit intercept is cleared by one forced odd step. -/
theorem terminating (a k N : ℕ) : ∃ n ≥ N,∃ j : ℕ,T^[j] (a+3^k*n)=1 :=by
  let r:=(a+1)%2
  have odd : (a+3^k*r)%2=1 :=by
    have po : Odd (3^k):=(by decide : Odd 3).pow
    have sm : (3^k)%2=1:=Nat.odd_iff.mp po
    rw [Nat.add_mod,Nat.mul_mod,sm];unfold r;omega
  let b:=(3*(a+3^k*r)+1)/2
  have ab : 2*b=3*(a+3^k*r)+1:=by
    unfold b
    have p : (3*(a+3^k*r)+1)%2=0:=by omega
    omega
  have unit : b%3≠0:=by omega
  obtain ⟨e,n,ge,pow⟩:=large b (k+1) N unit
  refine ⟨r+2*n,by omega,e+1,?_⟩
  rw [Function.iterate_succ_apply]
  have shape : a+3^k*(r+2*n)=a+3^k*r+2*(3^k*n) :=by ring
  have o : ¬Even (a+3^k*(r+2*n)) :=by rw [shape,Nat.even_iff];omega
  rw [shortcutStep,if_neg o,shape]
  have next : (3*(a+3^k*r+2*(3^k*n))+1)/2=b+3^(k+1)*n :=by
    rw [pow_succ]
    have eq:3*(a+3^k*r+2*(3^k*n))+1=2*(b+(3^k*3)*n) :=by
      linear_combination -ab
    rw [eq];omega
  rw [next,pow];exact sink _
#print axioms large
#print axioms terminating
end CollatzConjecture.WalletTernaryPowers
