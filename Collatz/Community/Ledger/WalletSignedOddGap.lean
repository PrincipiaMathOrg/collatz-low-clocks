import Collatz.Community.Ledger.WalletFixedShellSelf
import Collatz.Community.Ledger.WalletDebtZero
namespace CollatzConjecture.WalletSignedOddGap
open WalletMatchedCycles (follow advance)

theorem absorbing (j : ℕ) : (follow 1 j (-1)).1 = -1 :=by
  induction j with
  | zero=>rfl
  | succ k ih=>simpa only [follow,show advance 1 (-1)= -1 by decide] using ih

theorem even_drop {x : ℤ} (ev : x%2=0) (away : advance 1 x≠ -1) :
    |x+1|≤3*|advance 1 x+1| :=by
  simp [advance,ev] at away ⊢
  rcases le_total 0 (x+1) with a|a <;> rcases le_total 0 (x/2+1) with b|b <;>
    simp [abs_of_nonneg,abs_of_nonpos,a,b] <;> omega

theorem odd_gain {x : ℤ} (od : x%2≠0) :
    3*|x+1|=2*|advance 1 x+1| :=by
  simp [advance,od]
  rcases le_total 0 (x+1) with a|a <;> rcases le_total 0 ((3*x+1)/2+1) with b|b <;>
    simp [abs_of_nonneg,abs_of_nonpos,a,b] <;> omega

theorem odd_count (j : ℕ) (x : ℤ) : (follow 1 j x).2≤j :=by
  induction j generalizing x with
  | zero=>rfl
  | succ k ih=>
    simp only [follow]; split <;> have h:=ih (advance 1 x) <;> omega

theorem drift (j : ℕ) (x : ℤ) (away : (follow 1 j x).1≠ -1) :
    (3:ℤ)^(follow 1 j x).2*|x+1|≤
    2^(follow 1 j x).2*3^(j-(follow 1 j x).2)*|(follow 1 j x).1+1| :=by
  induction j generalizing x with
  | zero=>simp [follow]
  | succ j ih=>
    let n:=advance 1 x
    have future : (follow 1 j n).1 ≠ -1 := away
    have here : n≠ -1 :=by intro eq;apply future;rw [eq,absorbing]
    have inp:=ih n future
    have cnt: (follow 1 j n).2≤j:=odd_count j n
    change (3:ℤ)^((if x%2=0 then 0 else 1)+(follow 1 j n).2)*|x+1|≤
      2^((if x%2=0 then 0 else 1)+(follow 1 j n).2)*3^(j+1-((if x%2=0 then 0 else 1)+(follow 1 j n).2))*|(follow 1 j n).1+1|
    by_cases ev:x%2=0
    · simp only [ev,ite_true,Nat.zero_add]
      rw [show j+1-(follow 1 j n).2=j-(follow 1 j n).2+1 by omega,pow_succ]
      have est:=mul_le_mul_of_nonneg_left (even_drop ev here) (show 0≤(3:ℤ)^(follow 1 j n).2 by positivity)
      change _≤_* (3*|n+1|) at est
      linarith only [est,inp]
    · simp only [ev,ite_false,Nat.one_add,pow_succ, Nat.succ_sub_succ_eq_sub]
      have norm:=congrArg (fun w:ℤ=>3^(follow 1 j n).2*w) (odd_gain ev)
      change _= (3:ℤ)^(follow 1 j n).2*(2*|n+1|) at norm
      linarith only [norm,inp]

theorem obstruction (j : ℕ) (x : ℤ) (away : (follow 1 j x).1≠ -1) :
    (3:ℤ)^(follow 1 j x).2≤2^(follow 1 j x).2*3^(j-(follow 1 j x).2)*|(follow 1 j x).1+1| :=by
  have nz : x≠ -1 :=by intro h;apply away;rw [h,absorbing]
  have lb : (1:ℤ)≤|x+1|:=by rcases le_total 0 (x+1) with a|a <;> simp [abs_of_nonneg,abs_of_nonpos,a] <;> omega
  exact (le_mul_of_one_le_right (by positivity) lb).trans (drift j x away)

#print axioms drift
#print axioms obstruction
end CollatzConjecture.WalletSignedOddGap
