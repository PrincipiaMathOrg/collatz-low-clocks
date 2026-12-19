import Collatz.Community.Ledger.Lower16DoublePurchase
namespace CollatzConjecture.Lower16DoubleCost
open Lower16DoublePurchase (Hit r k)
open Lower16DutyEndpoints (b X)
open OriginalEvenIntervalPrice (actualRate)
set_option exponentiation.threshold 10000
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
abbrev scale:=actualRate*196609
private theorem upper : 177147*scale<1328*2^88*4^r :=by decide +kernel
private theorem lower : 177147*scale*(3^33*3^r+1)<1328*2^88*4^r*2^k :=by decide +kernel
theorem both {t w u : ℕ} (hit : Hit t (4^r*w)) (div : 1+3^33*(3^r*w)=2^k*u)
    (pos : 0<w) : scale*w<b t ∧ scale*u<b t :=by
  have base : 1328*2^88*4^r*w ≤ 177147*b t :=by
    calc
      _ ≤ 1328*(143731+2^88*(4^r*w)) :=by ring_nf;omega
      _ = 177147*(1328*X t) :=by rw [←hit];ring
      _ ≤ _ :=Nat.mul_le_mul_left _ (Lower16DutyCutoff.range t).1
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=177147)
    calc
      _ = (177147*scale)*w :=by ring
      _ < _ :=Nat.mul_lt_mul_of_pos_right upper pos
      _ ≤ _ :=base
  · apply Nat.lt_of_mul_lt_mul_left (a:=177147*2^k)
    calc
      _ = 177147*scale*(2^k*u) :=by ring
      _ = 177147*scale*(1+3^33*(3^r*w)) :=by rw [div]
      _ ≤ 177147*scale*((3^33*3^r+1)*w) :=by
        apply Nat.mul_le_mul_left
        rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
        omega
      _ = (177147*scale*(3^33*3^r+1))*w :=by ring
      _ < (1328*2^88*4^r*2^k)*w :=Nat.mul_lt_mul_of_pos_right lower pos
      _ = 2^k*(1328*2^88*4^r*w) :=by ring
      _ ≤ 2^k*(177147*b t) :=Nat.mul_le_mul_left _ base
      _ = _ :=by ring
#print axioms both
end CollatzConjecture.Lower16DoubleCost
