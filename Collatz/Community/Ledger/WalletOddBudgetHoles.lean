import Collatz.Community.Ledger.WalletOddBudgetSparse
namespace CollatzConjecture.WalletOddBudgetHoles
open WalletOddBudgetSparse (Back)
open WalletWholeWindow (T)

private theorem next (a : ℕ) (ap : 0<a) : T (2*a-1)=3*a-1 :=by
  have no : ¬Even (2*a-1) :=by rw [Nat.even_iff];omega
  rw [T,shortcutStep,if_neg no];omega

theorem forbidden {S : ℕ→Prop} (off : ∀ n,S n→n%4≠3) (q v : ℕ) (vp : 0<v) :
    ¬Back S (fun _=>q) (2^(q+2)*v-1) :=by
  induction q generalizing v with
  | zero =>
    rintro ⟨d,hit,charge⟩
    have shape : (2^(0+2)*v-1)%4=3 :=by omega
    have no : ¬Even (2^(0+2)*v-1) :=by rw [Nat.even_iff];omega
    cases d with
    | zero => exact off _ hit shape
    | succ d => rw [shortcutOddCount,if_neg no] at charge;dsimp only at charge;omega
  | succ q ih =>
    rintro ⟨d,hit,charge⟩
    have power : 2^(q+1+2)=4*(2^(q+1)) :=by ring
    have pos : 0<2^(q+1)*v :=Nat.mul_pos (Nat.two_pow_pos _) vp
    have eq : 2^(q+1+2)*v=4*(2^(q+1)*v) :=by rw [power,Nat.mul_assoc]
    have shape : (2^(q+1+2)*v-1)%4=3 :=by rw [eq];omega
    have no : ¬Even (2^(q+1+2)*v-1) :=by rw [Nat.even_iff,eq];omega
    cases d with
    | zero => exact off _ hit shape
    | succ d =>
      have jump : T (2^(q+1+2)*v-1)=2^(q+2)*(3*v)-1 :=by
        have pow : 2^(q+1+2)*v=2*(2^(q+2)*v) :=by ring
        rw [pow,next _ (Nat.mul_pos (Nat.two_pow_pos _) vp)]
        ring_nf
      rw [Function.iterate_succ_apply,jump] at hit
      rw [shortcutOddCount,if_neg no] at charge
      change shortcutOddCount d (T (2^(q+1+2)*v-1))+1≤q+1 at charge
      rw [jump] at charge
      exact ih (3*v) (by omega) ⟨d,hit,Nat.le_of_succ_le_succ charge⟩

theorem gaps {S : ℕ→Prop} (off : ∀ n,S n→n%4≠3) (q t : ℕ) :
    ∃ i<2^(q+2),¬Back S (fun _=>q) (t+i) :=by
  let m:=2^(q+2)
  have mp : 0 < m :=Nat.two_pow_pos _
  have lt:=Nat.mod_lt t mp
  have rep:=Nat.mod_add_div t m
  let i:=m-1-t%m
  have ni : t+i=m*(t/m+1)-1 :=by dsimp [i];rw [Nat.mul_add,Nat.mul_one];omega
  refine ⟨i,by dsimp [i];change _ < m;omega,?_⟩
  rw [ni]
  exact forbidden off q (t/m+1) (Nat.succ_pos _)
#print axioms forbidden
#print axioms gaps
end CollatzConjecture.WalletOddBudgetHoles
