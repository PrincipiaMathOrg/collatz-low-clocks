import Collatz.Community.Ledger.B09ThinCore

/-! Count either value of the fork flag on any positive progression
of odd step, by splitting off the odd entries at each halving. -/
namespace CollatzConjecture.B09FlagCount
open B09ThinCore B09FixedHop
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5500

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

theorem parts (f : ℕ → ℕ) (n : ℕ) :
    total f n = total (fun i => f (2*i)) ((n+1)/2) + total (fun i => f (2*i+1)) (n/2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,ih]
    by_cases ev : n%2=0
    · rw [show (n+1+1)/2=(n+1)/2+1 by omega,total,
        show 2*((n+1)/2)=n by omega,show (n+1)/2=n/2 by omega]
      omega
    · rw [show (n+1+1)/2=(n+1)/2 by omega,show (n+1)/2=n/2+1 by omega,
          show total (fun i => f (2*i+1)) (n/2+1) = total (fun i => f (2*i+1)) (n/2) + f (2*(n/2)+1) by rfl,
          show 2*(n/2)+1=n by omega]
      omega

def vote (b : Bool) (t : ℕ) := if flag t=b then 1 else 0
def tally (b : Bool) (a d n : ℕ) := total (fun i => vote b (a+d*i)) n
def bonus (b : Bool) (a : ℕ) := if decide (a%4=3)=b then 1 else 0

theorem odds (b : Bool) (a d n : ℕ) (o : a%2=1) (h : d%2=1) :
    tally b a (2*d) n = (n+bonus b a)/2 := by
  have e (i : ℕ) : (a+2*d*i)%4=(a+2*i)%4 := by
    rw [Nat.add_mod,Nat.mul_mod (2*d),show 2*d%4=2 by omega,Nat.add_mod a (2*i),Nat.mul_mod 2 i]
  have g (i : ℕ) : flag (a+2*d*i)=decide ((a+2*i)%4=3) := by
    rw [flag,dite_eq_right (by have r := e i;omega),e]
  induction n with
  | zero => unfold tally total bonus;split <;> omega
  | succ n ih =>
    unfold tally at ih ⊢
    rw [total,ih]
    unfold vote bonus
    rw [g]
    cases b <;> simp only [decide_eq_true_eq,decide_eq_false_iff_not] <;> split_ifs <;> omega

theorem even (b : Bool) (a d n : ℕ) (p : 0<a) (o : a%2=0) :
    tally b a (2*d) n = tally (!b) (a/2) d n := by
  unfold tally
  congr 1
  funext i
  unfold vote
  rw [show a+2*d*i=2*(a/2+d*i) by rw [mul_add 2,←mul_assoc 2 d];omega,
      reverseFlag (by omega)]
  cases b <;> simp

theorem split_count (b : Bool) (a d n : ℕ) (p : 0<a) (h : d%2=1) :
    tally b a d n =
      if a%2=0 then (n/2+bonus b (a+d))/2 + tally (!b) (a/2) d ((n+1)/2)
      else ((n+1)/2+bonus b a)/2 + tally (!b) ((a+d)/2) d (n/2) := by
  have m : tally b a d n = tally b a (2*d) ((n+1)/2) + tally b (a+d) (2*d) (n/2) := by
    unfold tally
    rw [parts]
    congr 2 <;> funext i <;> congr 1 <;> ring
  rw [m]
  split_ifs with f
  · rw [even b _ _ _ p f,odds b _ d _ (by omega) h,add_comm]
  rw [odds b _ _ _ (by omega) h,even b _ _ _ (by omega) (by omega)]

def estimate : ℕ → Bool → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,_ => 0
  | k+1,b,a,d,n =>
    if a%2=0 then (n/2+bonus b (a+d))/2 + estimate k (!b) (a/2) d ((n+1)/2)
    else ((n+1)/2+bonus b a)/2 + estimate k (!b) ((a+d)/2) d (n/2)

theorem lower (k : ℕ) (b : Bool) (a d n : ℕ) (p : 0<a) (h : d%2=1) :
    estimate k b a d n ≤ tally b a d n := by
  induction k generalizing b a n with
  | zero => rw [estimate];omega
  | succ k ih =>
    rw [estimate,split_count b a d n p h]
    split_ifs <;> exact Nat.add_le_add_left (ih _ _ _ (by omega)) _

theorem balance (k : ℕ) (b : Bool) (a d n : ℕ) (p : 0<a) (h : d%2=1) :
    2^k*n < 2^k*(2*tally b a d n+k+1)+n := by
  induction k generalizing b a n with
  | zero => simp only [pow_zero,one_mul];omega
  | succ k ih =>
    rw [split_count b a d n p h,pow_succ']
    split_ifs with f
    · have e := ih (!b) (a/2) ((n+1)/2) (by omega)
      have u := Nat.mul_le_mul_left (2*2^k) (show n≤2*((n/2+bonus b (a+d))/2)+(n+1)/2+1 by omega)
      have q : 2*((n+1)/2)≤n+1 := by omega
      linarith
    · have e := ih (!b) ((a+d)/2) (n/2) (by omega)
      have u := Nat.mul_le_mul_left (2*2^k) (show n≤2*(((n+1)/2+bonus b a)/2)+n/2+1 by omega)
      have q : 2*(n/2)≤n+1 := by omega
      linarith

#print axioms parts
#print axioms odds
#print axioms even
#print axioms split_count
#print axioms lower
#print axioms balance
end CollatzConjecture.B09FlagCount
