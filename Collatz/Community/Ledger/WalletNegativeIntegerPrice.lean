import Collatz.Community.Ledger.WalletSignedOddGap
namespace CollatzConjecture.WalletNegativeIntegerPrice
open WalletMatchedCycles (follow advance)
set_option maxHeartbeats 2500000

def height (x : ℤ) : ℤ:= if x= -2 then 40 else if x= -3 then 60 else if x= -4 then 90 else 27*(-x-1)
theorem lower {x : ℤ} (hx : x < -1) : 27≤height x :=by unfold height;split_ifs <;> omega
theorem upper {x : ℤ} (hx : x < -1) : 2*height x≤81*(-x-1) :=by unfold height;split_ifs <;> omega

theorem inward {x : ℤ} (hx : x< -1) (avoid : advance 1 x≠ -1) : advance 1 x< -1 :=by
  unfold advance at *;split_ifs at * <;> omega
theorem even {x : ℤ} (hx : x< -1) (hx2 : x%2=0) (avoid : advance 1 x≠ -1) :
    4*height x≤9*height (advance 1 x) :=by
  simp only [advance,hx2,ite_true] at avoid ⊢
  unfold height;split_ifs <;> omega
theorem odd {x : ℤ} (hx : x< -1) (hx2 : x%2≠0) :
    3*height x≤2*height (advance 1 x) :=by
  simp only [advance,hx2,ite_false]
  unfold height;split_ifs <;> omega

theorem drift (j : ℕ) (x : ℤ) (hx : x< -1) (avoid : (follow 1 j x).1≠ -1) :
    (3:ℤ)^(follow 1 j x).2*4^(j-(follow 1 j x).2)*height x≤
    2^(follow 1 j x).2*9^(j-(follow 1 j x).2)*height (follow 1 j x).1 :=by
  induction j generalizing x with
  | zero=>simp [follow]
  | succ j ih=>
    let n:=advance 1 x
    have f : (follow 1 j n).1≠ -1:=avoid
    have alive:n≠ -1:=by intro eq;apply f;rw [eq,WalletSignedOddGap.absorbing]
    have next:=ih n (inward hx alive) f
    let o:=(follow 1 j n).2
    let e:=j-o
    have cnt:o≤j:=WalletSignedOddGap.odd_count j n
    change (3:ℤ)^((if x%2=0 then 0 else 1)+o)*4^(j+1-((if x%2=0 then 0 else 1)+o))*height x≤
      2^((if x%2=0 then 0 else 1)+o)*9^(j+1-((if x%2=0 then 0 else 1)+o))*height (follow 1 j n).1
    change (3:ℤ)^o*4^e*height n≤2^o*9^e*height (follow 1 j n).1 at next
    by_cases ev:x%2=0
    · simp only [ev,ite_true,Nat.zero_add]
      rw [show j+1-o=e+1 by dsimp [e];omega,pow_succ,pow_succ]
      have est:=mul_le_mul_of_nonneg_left (even hx ev alive) (show 0≤(3:ℤ)^o*4^e by positivity)
      change _≤_* (9*height n) at est
      linarith only [est,next]
    · simp only [ev,ite_false,Nat.one_add,pow_succ,Nat.succ_sub_succ_eq_sub]
      change (3:ℤ)^o*3*4^e*height x≤2^o*2*9^e*height (follow 1 j n).1
      have est:=mul_le_mul_of_nonneg_left (odd hx ev) (show 0≤(3:ℤ)^o*4^e by positivity)
      change _≤_* (2*height n) at est
      linarith only [est,next]

#print axioms height
#print axioms drift
end CollatzConjecture.WalletNegativeIntegerPrice
