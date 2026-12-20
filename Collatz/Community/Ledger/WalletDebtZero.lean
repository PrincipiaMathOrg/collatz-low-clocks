import Collatz.Community.Ledger.WalletInverseDebt
namespace CollatzConjecture.WalletDebtZero
open WalletMatchedCycles (follow advance)

/-- This test prunes the open interval (-1/3,0) in the rational orbit. -/
def test (q : ℤ) : ℕ → ℤ → Bool
  | 0,x => decide (x=0)
  | h+1,x => if x=0 then true else if 0<3*x+q then false else test q h (advance q x)

private theorem safe_step {q x : ℤ} (pos : 0<q) (odd : q%2=1) (safe : 0<3*x+q) (nz : x≠0) :
   0<3*advance q x+q ∧ advance q x≠0 :=by
  unfold advance
  split <;> omega

private theorem safe {q x : ℤ} (pos : 0<q) (odd : q%2=1) (good : 0<3*x+q) (nz : x≠0)
    (h : ℕ) : (follow q h x).1≠0 :=by
  induction h generalizing x with
  | zero =>exact nz
  | succ h ih =>
    have n:=safe_step pos odd good nz
    exact ih n.1 n.2

theorem correct {q : ℤ} (pos : 0<q) (odd : q%2=1) (h : ℕ) (x : ℤ) :
    test q h x=true ↔ (follow q h x).1=0 :=by
  induction h generalizing x with
  | zero =>simp [test,follow]
  | succ h ih =>
    by_cases z:x=0
    · subst x
      have loop:=WalletMatchedReturn.periodic (by rfl : follow q 0 0=(0,0))
        (by simp [follow,advance] : follow q 1 0=(0,0)) (h+1)
      simp only [zero_add,one_mul,zero_mul] at loop
      rw [loop];simp [test]
    · by_cases g:0<3*x+q
      · simp [test,z,g,safe pos odd g z (h+1)]
      · simp only [test,z,g,ite_false,Bool.false_eq_true,decide_eq_true_eq]
        exact ih _

#print axioms correct
end CollatzConjecture.WalletDebtZero
