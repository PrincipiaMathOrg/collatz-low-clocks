import Collatz.Community.Ledger.WalletWholePairBarrier
import Collatz.Community.Ledger.WalletWholePairZero
import Collatz.Community.Ledger.WalletSixArmMiddle
namespace CollatzConjecture.WalletWholePairDepth
open WalletWholeH1 (b)
open WalletWholePairBook (arm)
open WalletSixArmThreshold (last price_lower price_upper)
open OriginalEvenIntervalPrice (actualRate)
open private pos_iter from Collatz.Community.Ledger.WalletSixArmMiddle
set_option maxHeartbeats 500000
set_option exponentiation.threshold 10000
set_option maxRecDepth 7000
def Both (q H : ℕ) : Prop := ∀ a : Bool,∃ j≤H,actualRate*last (shortcutStep^[j] (arm a q))<b q
def Eventual (d seed m : ℕ) : Prop :=∃ r<2^d,∃ N H,∀ n,N≤n → Both (seed+m*(r+2^d*n)) H
theorem exact (d seed m : ℕ) (odd : Odd m) : Eventual d seed m ↔ 2138≤d :=by
  constructor
  · rintro ⟨r,_,N,H,run⟩
    by_contra! early
    obtain ⟨a,z,_,bad⟩:=WalletWholePairBarrier.fixed (seed+m*r) m H odd
    let p:=z+2^H*N
    let n:=2^(2137-d)*p
    have np : N≤n:=by
      have small : N≤p:=by dsimp [p];have:=Nat.le_mul_of_pos_left N (Nat.two_pow_pos H);omega
      exact small.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    let q:=seed+m*(r+2^d*n)
    have cost:=bad N
    have eq : seed+m*r+2^2137*m*(z+2^H*N)=q:=by
      dsimp only [q,n,p]
      rw [show (2:ℕ)^2137=2^d*2^(2137-d) by rw [←pow_add,show d+(2137-d)=2137 by omega]];ring
    dsimp only at cost;rw [eq] at cost
    obtain ⟨j,lim,cheap⟩:=run n np a
    have bp : 0<b q:=by dsimp [b];omega
    have ap : 0<arm a q:=by cases a <;> dsimp [arm] <;> omega
    exact (not_lt_of_ge ((cost j lim).trans (price_lower (pos_iter ap j)))) cheap
  intro large
  obtain ⟨r,hr,nice⟩:=WalletWholePairZero.cell seed m odd
  refine ⟨r,hr.trans_le (Nat.pow_le_pow_right (by decide) large),0,2144,?_⟩
  intro n _ a
  have hit:=nice (2^(d-2138)*n)
  have eq : (2:ℕ)^2138*(2^(d-2138)*n)=2^d*n:=by rw [←Nat.mul_assoc,←pow_add,show 2138+(d-2138)=d by omega]
  rw [eq] at hit
  obtain ⟨u,up,fit,lo,hi⟩:=WalletWholePairZero.values hit
  have cheap:=(price_upper up).trans_lt fit
  refine ⟨2144,le_rfl,?_⟩
  cases a
  · exact (congrArg (fun n=>actualRate*last n<b (seed+m*(r+2^d*_))) lo).mpr cheap
  · exact (congrArg (fun n=>actualRate*last n<b (seed+m*(r+2^d*_))) hi).mpr cheap
#print axioms exact
end CollatzConjecture.WalletWholePairDepth
