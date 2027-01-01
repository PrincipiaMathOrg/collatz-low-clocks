import Collatz.Community.Ledger.WalletInverseFirstPrice
import Collatz.Community.Ledger.WalletWholeCalledExit
namespace CollatzConjecture.WalletTwoPlacePrice
open WalletInverseSquare (oddMoves)
open WalletWholeCalledExit (B Y)
local notation "T" =>shortcutStep
set_option maxHeartbeats 2000000
theorem lower (j n : ℕ) : 3^(oddMoves n j)*n≤2^j*T^[j] n :=by
  induction j with
  | zero =>simp [oddMoves]
  | succ j ih =>
    let m:=T^[j] n
    rw [Function.iterate_succ_apply']
    change 3^(oddMoves n j+if Even m then 0 else 1)*n≤2^(j+1)*T m
    change _≤2^j*m at ih
    by_cases ev:Even m
    · have step : 2*T m=m :=by unfold shortcutStep;rw [if_pos ev];obtain ⟨u,eq⟩:=ev;omega
      simp only [if_pos ev,Nat.add_zero,pow_succ]
      calc
        _ ≤ 2^j*m :=ih
        _ = 2^j*2*T m :=by rw [Nat.mul_assoc,step]
    · have step : 2*T m=3*m+1 :=by unfold shortcutStep;rw [if_neg ev];rw [Nat.even_iff] at ev;omega
      simp only [if_neg ev,pow_succ]
      calc
        _ = 3*(3^oddMoves n j*n) :=by ring
        _ ≤ 3*(2^j*m) :=Nat.mul_le_mul_left _ ih
        _ = 2^j*(3*m) :=by ring
        _ ≤ 2^j*(3*m+1) :=Nat.mul_le_mul_left _ (Nat.le_succ _)
        _ = 2^j*2*T m :=by rw [Nat.mul_assoc,step]

private theorem price {y n p q err : ℕ} (small : 3^21*n<2^28*y)
    (fit : p*y≤q*n+err) (cut : 3^21*err≤y) (qp : 0<q) : 3^21*p≤2^28*q :=by
  by_contra! fail
  have A:=Nat.mul_le_mul_right y (show 2^28*q+1≤3^21*p by omega)
  have B:=Nat.mul_le_mul_left (3^21) fit
  have C:=Nat.mul_lt_mul_of_pos_left small qp
  nlinarith only [A,B,C,cut]

theorem actual {H v n j k : ℕ} (large : 3^H≤243*v) (jk : j≤H) (kk : k≤H)
    (wallet : n≤2*B v) (meet : T^[k] n=T^[j] (Y v)) :
    3^21*2^(k-j)*3^(oddMoves (Y v) j)≤2^28*2^(j-k)*3^(oddMoves n k) :=by
  have here : 3^21*n<2^28*Y v :=by unfold B at wallet;unfold Y;norm_num;omega
  have minY : 3^(21+H)≤Y v :=by
    rw [pow_add]
    unfold Y;norm_num at *;omega
  have upper := WalletInverseFirstPrice.grow k n
  rw [meet] at upper
  have up : 2^k*T^[j] (Y v)≤3^(oddMoves n k)*n+3^k :=by
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans upper
  have lo:=lower j (Y v)
  by_cases rev : j≤k
  · let d:=k-j
    have add : k=d+j :=by dsimp [d];omega
    have pow : (2:ℕ)^k=2^d*2^j :=by rw [←pow_add,←add]
    have bound := Nat.mul_le_mul_left (2^d) lo
    have fit : (2^d*3^oddMoves (Y v) j)*Y v≤3^oddMoves n k*n+3^k :=by
      rw [pow] at up;nlinarith only [bound,up]
    have cut : 3^21*3^k≤Y v :=by
      rw [←pow_add];exact (Nat.pow_le_pow_right (by decide) (by omega : 21+k≤21+H)).trans minY
    have got:=price here fit cut (by positivity)
    simpa only [Nat.sub_eq_zero_of_le rev,pow_zero,mul_one,Nat.mul_assoc,d] using got
  · let d:=j-k
    have add : j=d+k :=by dsimp [d];omega
    have pow : (2:ℕ)^j=2^d*2^k :=by rw [←pow_add,←add]
    have bound:=Nat.mul_le_mul_left (2^d) up
    have fit : 3^oddMoves (Y v) j*Y v≤(2^d*3^oddMoves n k)*n+2^d*3^k :=by
      rw [pow] at lo;nlinarith only [lo,bound]
    have cut : 3^21*(2^d*3^k)≤Y v :=by
      have small : (2:ℕ)^d≤3^d :=Nat.pow_le_pow_left (by decide) d
      calc
        _ ≤ 3^21*(3^d*3^k) :=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ small)
        _ = 3^(21+j) :=by rw [←pow_add,←add,pow_add]
        _ ≤ Y v :=(Nat.pow_le_pow_right (by decide) (by omega : 21+j≤21+H)).trans minY
    have got:=price here fit cut (by positivity)
    simpa only [Nat.sub_eq_zero_of_le (by omega : k≤j),pow_zero,mul_one,Nat.mul_assoc,d] using got

#print axioms actual
end CollatzConjecture.WalletTwoPlacePrice
