import Collatz.Community.Ledger.Lower16DutyEndpoints
import Collatz.Community.Ledger.Row314SmallerTransfers
namespace CollatzConjecture.Lower16DutyContraction
open Lower16DutyEndpoints (X b lower upper)
open Row314SmallerTransfers (Meets)
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 4096

theorem period (c : ℕ) (step : ∀ y, shortcutStep^[2] (c+4*y)=c+3*y) (k w : ℕ) :
    shortcutStep^[2*k] (c+4^k*w)=c+3^k*w :=by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Function.iterate_add_apply,show c+4^(k+1)*w=c+4*(4^k*w) by rw [pow_succ];ring,step]
    rw [show 3*(4^k*w)=4^k*(3*w) by ring,ih,pow_succ]
    ring

theorem steps1 (y : ℕ) : shortcutStep^[2] (1+4*y)=1+3*y :=
  lift (i:=2) (j:=0) (b:=1) (n:=1) (bs:=4) (ns:=3) (by decide +kernel) y
theorem steps2 (y : ℕ) : shortcutStep^[2] (2+4*y)=2+3*y :=
  lift (i:=2) (j:=0) (b:=2) (n:=2) (bs:=4) (ns:=3) (by decide +kernel) y

def x (k w : ℕ):=2+3^12*(3^k*w)
def y (k w : ℕ):=1+3^14*(3^k*w)
theorem contact (t k w : ℕ) (hit : X t=1+2^20*(4^k*w)) :
    Meets (b t) (x k w) ∧ Meets (9*b t-1) (y k w) :=by
  have lo : 9*X t-7=2+(2^20*9)*(4^k*w) :=by rw [hit];omega
  have hi : 2187*X t-1777=410+(2^20*2187)*(4^k*w) :=by rw [hit];omega
  have small1 := lift (i:=20) (j:=0) (b:=2) (n:=2) (bs:=2^20*9) (ns:=3^12) (by decide +kernel) (4^k*w)
  have small2 := lift (i:=20) (j:=0) (b:=410) (n:=1) (bs:=2^20*2187) (ns:=3^14) (by decide +kernel) (4^k*w)
  change shortcutStep^[20] (2+(2^20*9)*(4^k*w))=2+3^12*(4^k*w) at small1
  change shortcutStep^[20] (410+(2^20*2187)*(4^k*w))=1+3^14*(4^k*w) at small2
  constructor
  · refine ⟨2*k+(20+50),0,?_⟩
    rw [Function.iterate_add_apply,Function.iterate_add_apply,lower,lo,small1,
      show 3^12*(4^k*w)=4^k*(3^12*w) by ring,period 2 steps2]
    change 2+3^k*(3^12*w)=2+3^12*(3^k*w)
    ring
  · refine ⟨2*k+(20+50),0,?_⟩
    rw [Function.iterate_add_apply,Function.iterate_add_apply,upper,hi,small2,
      show 3^14*(4^k*w)=4^k*(3^14*w) by ring,period 1 steps1]
    change 1+3^k*(3^14*w)=1+3^14*(3^k*w)
    ring

def coeff : ℕ:=196609*(3^14+2)
def laps (M : ℕ):=3*((coeff*M).log2+1)
theorem boost (e : ℕ) : 2^e*3^(3*e)≤4^(3*e) :=by
  rw [pow_mul,pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (by decide +kernel) e
theorem budget (M t w : ℕ) (pos : 0<w) (hit : X t=1+2^20*(4^(laps M)*w)) :
    M*(196609*max (x (laps M) w) (y (laps M) w)) < b t :=by
  let k:=laps M
  have high : max (x k w) (y k w)≤(3^14+2)*(3^k*w) :=by
    have one : 0<3^k*w :=Nat.mul_pos (by positivity) pos
    apply max_le <;> simp only [x,y] <;> norm_num <;> omega
  have lim : coeff*M*3^k≤4^k :=by
    exact (Nat.mul_le_mul_right (3^k) ((Nat.lt_log2_self (n:=coeff*M)).le)).trans (boost _)
  calc
    M*(196609*max (x k w) (y k w)) ≤ M*(196609*((3^14+2)*(3^k*w))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ high)
    _ = (coeff*M*3^k)*w :=by unfold coeff;ring
    _ ≤ 4^k*w :=Nat.mul_le_mul_right _ lim
    _ < X t :=by rw [hit];change 4^k*w<1+2^20*(4^k*w);omega
    _ < b t :=Lower16DutyEndpoints.large t
#print axioms contact
#print axioms budget
end CollatzConjecture.Lower16DutyContraction
