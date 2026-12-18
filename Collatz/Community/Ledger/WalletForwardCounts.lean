import Collatz.Community.Ledger.WalletForwardBoundary
import Collatz.Community.Ledger.Row314CommonRank
namespace CollatzConjecture.WalletForwardCounts
open Finset
open ThreeGradeLadder (step_even_add step_odd_add)
local notation "T" =>shortcutStep
set_option maxHeartbeats 2000000

def alive : ℕ→ℕ→ℕ→ℕ→Bool
  | 0,a,b,_=>decide (b≤a)
  | n+1,a,b,x=>decide (b≤a) && alive n (if x%2=0 then a else 3*a) (2*b) (T x)

def count : ℕ→ℕ→ℕ→ℕ
  | 0,a,b=> (decide (b≤a)).toNat
  | n+1,a,b=>if b≤a then count n a (2*b)+count n (3*a) (2*b) else 0

private theorem pairs (N : ℕ) (f : ℕ→ℕ) :
    (∑ t ∈ range (2*N),f t)=(∑ t ∈ range N,(f (2*t)+f (2*t+1))) :=by
  induction N with
  | zero =>simp
  | succ N ih =>
    rw [Nat.mul_succ,show 2*N+2=(2*N+1)+1 by omega]
    rw [sum_range_succ,sum_range_succ,ih,sum_range_succ]
    omega

theorem exact_count (n a b x s : ℕ) (unit : s%2=1) :
    (∑ t ∈ range (2^n),(alive n a b (x+s*t)).toNat)=count n a b :=by
  induction n generalizing a b x s with
  | zero =>simp [alive,count]
  | succ n ih =>
    rw [show (2:ℕ)^(n+1)=2*2^n by ring,pairs,sum_add_distrib]
    by_cases keep : b≤a
    · have sub (m : ℕ) :
        (∑ t ∈ range (2^n),(alive (n+1) a b (m+2*(s*t))).toNat)=
        if m%2=0 then count n a (2*b) else count n (3*a) (2*b) :=by
        rcases Nat.mod_two_eq_zero_or_one m with ev|od
        · have e (t : ℕ) : (m+2*(s*t))%2=0 :=by omega
          simp only [alive,decide_eq_true keep,Bool.true_and,e,if_pos rfl,step_even_add _ _ ev,ev]
          simpa using ih a (2*b) (T m) s unit
        · have e (t : ℕ) : (m+2*(s*t))%2≠0 :=by omega
          simp only [alive,decide_eq_true keep,Bool.true_and,if_neg (e _),step_odd_add _ _ od,od]
          simpa [Nat.mul_assoc] using ih (3*a) (2*b) (T m) (3*s) (by omega)
      have left (t : ℕ) : x+s*(2*t)=x+2*(s*t) :=by ring
      have right (t : ℕ) : x+s*(2*t+1)=(x+s)+2*(s*t) :=by ring
      simp only [left,right,sub,count,if_pos keep]
      rcases Nat.mod_two_eq_zero_or_one x with ev|od
      · rw [if_pos ev,if_neg (show (x+s)%2≠0 by omega)]
      · rw [if_neg (by omega : x%2≠0),if_pos (show (x+s)%2=0 by omega),Nat.add_comm]
    · simp [alive,count,keep]
#print axioms exact_count
end CollatzConjecture.WalletForwardCounts
