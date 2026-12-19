import Collatz.Community.Ledger.WalletTwoPlacePrice
namespace CollatzConjecture.WalletDonorSlope
open WalletInverseSquare (oddMoves)
open WalletWholeCalledExit (O Y)
open WalletTwoPlacePrice (lower)
local notation "T" =>shortcutStep
set_option maxHeartbeats 2000000
private theorem price {u y n p q err : ℕ} (small : 3^19*n<(u*2^26)*y)
    (fit : p*y≤q*n+err) (cut : 3^19*err≤y) (qp : 0<q) : 3^19*p≤(u*2^26)*q :=by
  by_contra! fail
  have A:=Nat.mul_le_mul_right y (show (u*2^26)*q+1≤3^19*p by omega)
  have B:=Nat.mul_le_mul_left (3^19) fit
  have C:=Nat.mul_lt_mul_of_pos_left small qp
  nlinarith only [A,B,C,cut]

theorem actual {H v n j k u : ℕ} (up : 0<u) (large : 3^H≤2187*v) (jk : j≤H) (kk : k≤H)
    (wallet : n≤u*O v) (meet : T^[k] n=T^[j] (Y v)) :
    3^19*2^(k-j)*3^(oddMoves (Y v) j)≤(u*2^26)*2^(j-k)*3^(oddMoves n k) :=by
  have here : 3^19*n<(u*2^26)*Y v :=by
    have lt : 3^19*O v<2^26*Y v :=by unfold O Y;norm_num;omega
    have mul:=Nat.mul_lt_mul_of_pos_left lt up
    have le:=Nat.mul_le_mul_left (3^19) wallet
    nlinarith only [mul,le]
  have minY : 3^(19+H)≤Y v :=by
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
    have cut : 3^19*3^k≤Y v :=by
      rw [←pow_add];exact (Nat.pow_le_pow_right (by decide) (by omega : 19+k≤19+H)).trans minY
    have got:=price here fit cut (by positivity)
    simpa only [Nat.sub_eq_zero_of_le rev,pow_zero,mul_one,Nat.mul_assoc,d] using got
  · let d:=j-k
    have add : j=d+k :=by dsimp [d];omega
    have pow : (2:ℕ)^j=2^d*2^k :=by rw [←pow_add,←add]
    have bound:=Nat.mul_le_mul_left (2^d) up
    have fit : 3^oddMoves (Y v) j*Y v≤(2^d*3^oddMoves n k)*n+2^d*3^k :=by
      rw [pow] at lo;nlinarith only [lo,bound]
    have cut : 3^19*(2^d*3^k)≤Y v :=by
      have small : (2:ℕ)^d≤3^d :=Nat.pow_le_pow_left (by decide) d
      calc
        _ ≤ 3^19*(3^d*3^k) :=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ small)
        _ = 3^(19+j) :=by rw [←pow_add,←add,pow_add]
        _ ≤ Y v :=(Nat.pow_le_pow_right (by decide) (by omega : 19+j≤19+H)).trans minY
    have got:=price here fit cut (by positivity)
    simpa only [Nat.sub_eq_zero_of_le (by omega : k≤j),pow_zero,mul_one,Nat.mul_assoc,d] using got

#print axioms actual
end CollatzConjecture.WalletDonorSlope
