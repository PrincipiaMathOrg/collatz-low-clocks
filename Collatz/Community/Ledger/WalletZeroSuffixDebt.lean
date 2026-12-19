import Collatz.Community.Ledger.WalletActualDebt
namespace CollatzConjecture.WalletZeroSuffixDebt
open WalletInverseDebt (ones debt)

theorem minDebt (w : List Bool) : 3^ones w≤debt w+2^ones w :=by
  induction w with
  | nil=>decide
  | cons b w ih=>cases b <;> simp only [ones,debt,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero,pow_succ] <;> omega

theorem maxDebt (w : List Bool) : debt w+2^w.length≤2^(w.length-ones w)*3^ones w :=by
  induction w with
  | nil=>decide
  | cons b w ih=>
    have len:=WalletActualDebt.odds_le w
    cases b
    · simp only [ones,debt,List.length_cons,Bool.false_eq_true,ite_false,Nat.add_zero]
      rw [show w.length+1-ones w=w.length-ones w+1 by omega,pow_succ,pow_succ]
      nlinarith only [ih]
    · simp only [ones,debt,List.length_cons,ite_true,Nat.succ_sub_succ_eq_sub,pow_succ]
      have one : 1≤2^(w.length-ones w):=Nat.one_le_pow _ _ (by decide)
      have up:=Nat.mul_le_mul_right (3^ones w) one
      nlinarith only [ih,up]

theorem gap (k : ℕ) : 2^(k+3) < 3^(k+2)+1 :=by
  induction k with
  | zero=>decide
  | succ k ih=>
    rw [show k+1+3=(k+3)+1 by omega,show k+1+2=(k+2)+1 by omega, pow_succ (2:ℕ) (k+3),pow_succ (3:ℕ) (k+2)]
    have pos : 0<3^(k+2):=by positivity
    omega

theorem only_one (w : List Bool) (same : 1+debt w=3^ones w) : ones w≤1 :=by
  cases w with
  | nil=>decide
  | cons b w=>
    cases b
    · simp only [ones,debt,Bool.false_eq_true,ite_false,Nat.add_zero] at same ⊢
      by_contra! large
      have low:=minDebt w
      obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le (show 2≤ones w by omega)
      have gg:=gap k
      rw [show k+3=(2+k)+1 by omega,show k+2=2+k by omega,pow_succ,←eq] at gg
      omega
    · simp only [ones,debt,ite_true,pow_succ] at same
      have od : Odd (3^ones w):=Odd.pow (by decide : Odd 3)
      obtain ⟨z,zz⟩:=od
      omega

#print axioms minDebt
#print axioms maxDebt
#print axioms only_one
end CollatzConjecture.WalletZeroSuffixDebt
