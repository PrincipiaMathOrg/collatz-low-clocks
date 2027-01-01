import Collatz.Community.Ledger.WalletSixArmBarrier
import Collatz.Community.Ledger.Lower16DoublePurchase
namespace CollatzConjecture.WalletSixArmThreshold
open Lower16DutyEndpoints (X b)
open WalletHardDonorBase (donor)
open WalletHardChainBase (other)
open WalletHardSixForms (middle)
open WalletSuffixKernel (M)
open WalletSixArmBarrier (floorRate)
open OriginalEvenIntervalPrice (actualRate)
set_option exponentiation.threshold 14000
set_option maxHeartbeats 450000
theorem fixed (h seed m H : ℕ) (small : h≤2114) (odd : Odd m) :
    ∃ r<2^H,∀ n,let t:=seed+2^h*m*(r+2^H*n)
      ∀ c∈[b t,donor t,other t],WalletSixArmBarrier.Miss (b t) c H ∧ WalletSixArmBarrier.Miss (b t) (9*c-1) H :=by
  obtain ⟨v,vr,w,head⟩:=WalletSuffixKernel.residue (X seed+361) 81 h (by decide)
  have vpos : 0<1+v:=by omega
  have base : X seed+(280+81*(1+v))=2^h*w :=by
    have c:=head 0;simp only [Nat.mul_zero,Nat.add_zero] at c;omega
  have bnd : 1536*(280+81*(1+v))≤floorRate :=by
    apply (Nat.mul_le_mul_left 1536 (Nat.add_le_add_left (Nat.mul_le_mul_left 81 (show 1+v≤2^2114 from (by omega : 1+v≤2^h).trans (Nat.pow_le_pow_right (by decide) small))) 280)).trans
    decide +kernel
  have os : Odd (3^39*m):=(show Odd (3^39:ℕ) by decide +kernel).mul odd
  obtain ⟨r,rb,u,tail⟩:=WalletSuffixKernel.residue w (3^39*m) H os
  refine ⟨r,rb,?_⟩
  intro n
  apply WalletSixArmBarrier.raw vpos _ bnd
  refine ⟨2^h*(u+3^39*m*n),?_⟩
  have aff (p : ℕ) : X (seed+p)=X seed+3^39*p:=by dsimp [X];ring
  rw [aff,show X seed+3^39*(2^h*m*(r+2^H*n))+(280+81*(1+v))=(X seed+(280+81*(1+v)))+2^h*((3^39*m)*(r+2^H*n)) by ring,
    base,←Nat.mul_add,tail n];ring
#print axioms fixed
end CollatzConjecture.WalletSixArmThreshold
