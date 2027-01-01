import Collatz.Community.Ledger.Lower16DutyPlacement
import Collatz.Community.Ledger.OriginalEvenIntervalPrice
namespace CollatzConjecture.Lower16DutyCutoff
open OriginalEvenIntervalPrice (actualRate)
open Lower16DutyEndpoints (X b)
open Lower16DutyContraction (x y)
set_option exponentiation.threshold 12000
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000
def k : ℕ:=5115
theorem range (t : ℕ) : 1328*X t≤b t ∧ b t≤1329*X t :=by
  dsimp [b,X,Lower16DutyEndpoints.z,Lower16SiblingPaths.B,NativeUpperPathAPI.value];omega
private theorem sufficient : actualRate*196609*(3^14+2)*3^k < 1328*2^20*4^k :=by decide +kernel
private theorem insufficient : 1329*(1+2^20)*4^5114≤actualRate*196609*3^14*3^5114 :=by decide +kernel
theorem exact_buy (t w : ℕ) (pos : 0<w) (hit : X t=1+2^20*(4^k*w)) :
    actualRate*(196609*max (x k w) (y k w))<b t :=by
  have one : 0<3^k*w :=Nat.mul_pos (by positivity) pos
  have high : max (x k w) (y k w)≤(3^14+2)*(3^k*w) :=by
    apply max_le <;> simp only [x,y] <;> norm_num <;> omega
  calc
    _ ≤ actualRate*(196609*((3^14+2)*(3^k*w))) :=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ high)
    _ = (actualRate*196609*(3^14+2)*3^k)*w :=by ring
    _ < (1328*2^20*4^k)*w :=Nat.mul_lt_mul_of_pos_right sufficient pos
    _ ≤ 1328*X t :=by rw [hit];ring_nf;omega
    _ ≤ b t :=(range t).1
theorem exact_miss (j t w : ℕ) (early : j≤5114) (pos : 0<w) (hit : X t=1+2^20*(4^j*w)) :
    b t ≤ actualRate*(196609*(y j w-1)) :=by
  let m:=5114-j
  have sum : j+m=5114 :=by dsimp [m];omega
  have reduced : (1329*(1+2^20)*4^j)*3^m ≤ (actualRate*196609*3^14*3^j)*3^m :=by
    calc
      _ ≤ (1329*(1+2^20)*4^j)*4^m :=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 1329*(1+2^20)*4^5114 :=by rw [←sum,pow_add];ring
      _ ≤ actualRate*196609*3^14*3^5114 :=insufficient
      _ = _ :=by rw [←sum,pow_add];ring
  have lim:=Nat.le_of_mul_le_mul_right reduced (by positivity : 0<3^m)
  have npos : 0<4^j*w :=Nat.mul_pos (by positivity) pos
  calc
    b t ≤ 1329*X t :=(range t).2
    _ ≤ (1329*(1+2^20)*4^j)*w :=by
      rw [hit,show (1329*(1+2^20)*4^j)*w=1329*((1+2^20)*(4^j*w)) by ring]
      omega
    _ ≤ (actualRate*196609*3^14*3^j)*w :=Nat.mul_le_mul_right _ lim
    _ = _ :=by unfold y;rw [Nat.add_sub_cancel_left];ring
#print axioms exact_buy
#print axioms exact_miss
end CollatzConjecture.Lower16DutyCutoff
