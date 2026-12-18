import Collatz.Community.Ledger.WalletCashTail
namespace CollatzConjecture.WalletProfileSlopes
open WalletWholeH1 (low high)
open WalletWholePairBook (coeff start)
set_option maxHeartbeats 700000
set_option maxRecDepth 8000
theorem periodic (k x n : ℕ) : shortcutSlope k (x+2^k*n)=shortcutSlope k x :=by
  let f:=shortcutStep^[k]
  have delta : f (x+2^k*n)+shortcutSlope k (x+2^k*n)=f x+shortcutSlope k x*n+shortcutSlope k x :=calc
    _ = f ((x+2^k*n)+2^k) :=by
      have plus:=shortcutIterate_add_pow k (x+2^k*n) 1
      simpa only [Nat.mul_one] using plus.symm
    _ = f (x+2^k*(n+1)) :=congrArg f (by ring)
    _ = _ :=(shortcutIterate_add_pow k x (n+1)).trans (by ring)
  have base : f (x+2^k*n)=f x+shortcutSlope k x*n:=shortcutIterate_add_pow k x n
  rw [base] at delta;omega
theorem product (j k x : ℕ) : shortcutSlope (j+k) x=shortcutSlope j x*shortcutSlope k (shortcutStep^[j] x) :=by
  induction j generalizing x with
  | zero=>simp [shortcutSlope]
  | succ j ih=>
    rw [Nat.succ_add,shortcutSlope,shortcutSlope,ih,Function.iterate_succ_apply];ring
theorem one_or_three (j x : ℕ) : shortcutSlope j x=1 ∨ 3 ≤ shortcutSlope j x :=by
  induction j generalizing x with
  | zero=>exact Or.inl rfl
  | succ j ih=>
    rw [shortcutSlope];rcases ih (shortcutStep x) with low|hi
    · rw [low,Nat.mul_one];split <;> decide
    · right;split <;> omega
theorem mono {i j : ℕ} (ij : i≤j) (x : ℕ) : shortcutSlope i x ≤ shortcutSlope j x:=by
  obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le ij;rw [eq,product]
  apply Nat.le_mul_of_pos_right;have h:=one_or_three k (shortcutStep^[i] x);omega
theorem constant {k x : ℕ} (unit : shortcutSlope k x=1) : 2^k∣x:=by
  induction k generalizing x with
  | zero=>simp
  | succ k ih=>
    rw [shortcutSlope] at unit
    by_cases even : Even x
    · have iseven:=even
      obtain ⟨u,eq⟩:=iseven
      rw [if_pos even,Nat.one_mul,shortcutStep,if_pos even] at unit
      obtain ⟨v,vv⟩:=ih unit
      refine ⟨v,?_⟩;rw [pow_succ];have cut : x=2*(x/2):=by omega
      rw [cut,vv];ring
    · rw [if_neg even] at unit;omega
theorem line (a : Bool) (q k n : ℕ) : start a (q+2^k*n)=start a q+2^k*(coeff a*n) :=by cases a <;> dsimp [start,coeff,low,high] <;> ring
theorem profile (a : Bool) (q k n : ℕ) :
    shortcutStep^[k] (start a (q+2^k*n))=shortcutStep^[k] (start a q)+shortcutSlope k (start a q)*(coeff a*n) ∧
    shortcutSlope k (start a (q+2^k*n))=shortcutSlope k (start a q) :=by
  rw [line,shortcutIterate_add_pow,periodic];exact ⟨rfl,rfl⟩
#print axioms constant
#print axioms product
end CollatzConjecture.WalletProfileSlopes
