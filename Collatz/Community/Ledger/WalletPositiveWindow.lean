import Collatz.Community.Ledger.WalletAffineUnitChain
namespace CollatzConjecture.WalletPositiveWindow
open AffineMergeChecker (Aff)
local notation "T" =>shortcutStep
/-- The two steps through one reduce the tangent by 3/4, uniformly along the
positive physical line. The first landing time need not be minimal. -/
theorem contact {a s i : ℕ} (room : 2^i∣s) (unit : T^[i] a=1) (y : ℕ) :
    T^[i+2] (a+s*(4*y))=T^[i] (a+s*(3*y)) :=by
  let f : Aff:=⟨a,s⟩
  let g:=Aff.step^[i] f
  have line (v : ℕ) : T^[i] (a+s*v)=g.a+g.s*v :=(WalletAffineUnitChain.eval_steps f i room v).symm
  have centre : g.a=1 :=by simpa using (line 0).symm.trans (by simpa using unit)
  rw [show i+2=2+i by omega,Function.iterate_add_apply,line,line,centre]
  change T (T (1+g.s*(4*y)))=1+g.s*(3*y)
  have first (n : ℕ) : T (1+4*n)=2+6*n :=by simp only [shortcutStep,Nat.even_iff];split <;> omega
  have second (n : ℕ) : T (2+6*n)=1+3*n :=by simp only [shortcutStep,Nat.even_iff];split <;> omega
  rw [show g.s*(4*y)=4*(g.s*y) by ring,first,second];ring

/-- Distinct clocks on the two arms are allowed. -/
theorem pair {a s i j : ℕ} (pos : 0<a) (room : 2^(max i j)∣s)
    (low : T^[i] a=1) (high : T^[j] (9*a-1)=1) (y : ℕ) :
    T^[i+2] (a+s*(4*y))=T^[i] (a+s*(3*y)) ∧
    T^[j+2] (9*(a+s*(4*y))-1)=T^[j] (9*(a+s*(3*y))-1) :=by
  have l : 2^i∣s :=(pow_dvd_pow _ (Nat.le_max_left _ _)).trans room
  have h : 2^j∣9*s :=((pow_dvd_pow _ (Nat.le_max_right _ _)).trans room).trans (dvd_mul_left _ _)
  refine ⟨contact l low _,?_⟩
  have eq (k : ℕ) : 9*(a+s*k)-1=9*a-1+9*s*k :=by rw [Nat.mul_add,Nat.mul_assoc];omega
  rw [eq,eq];exact contact h high _
#print axioms contact
#print axioms pair
end CollatzConjecture.WalletPositiveWindow
