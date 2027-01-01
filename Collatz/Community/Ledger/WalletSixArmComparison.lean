import Collatz.Community.Ledger.WalletSixArmPlacement
import Collatz.Community.Ledger.WalletSixArmMiddle
namespace CollatzConjecture.WalletSixArmThreshold
open Lower16DutyEndpoints (X b)
open WalletHardDonorBase (donor)
open WalletHardChainBase (other)
open WalletHardSixForms (middle)
open WalletSuffixKernel (M)
open WalletSixArmBarrier (floorRate)
open OriginalEvenIntervalPrice (actualRate)
set_option exponentiation.threshold 14000
open private pos_iter from Collatz.Community.Ledger.WalletSixArmMiddle
set_option maxHeartbeats 450000
def SomeArm (t H : ℕ) : Prop :=∃ c∈[b t,donor t,other t],∃ j≤H,
  actualRate*last (shortcutStep^[j] c)<b t ∨ actualRate*last (shortcutStep^[j] (9*c-1))<b t
def Eventual (d seed m : ℕ) : Prop := ∃ r<2^d,∃ N H,∀ n,N≤n → SomeArm (seed+m*(r+2^d*n)) H
theorem exact_depth (d seed m : ℕ) (odd : Odd m) : Eventual d seed m ↔ 2115≤d :=by
  constructor
  · rintro ⟨r,_,N,H,run⟩
    by_contra! early
    obtain ⟨z,_,fail⟩:=fixed d (seed+m*r) m H (by omega) odd
    let n:=z+2^H*N
    have big : N≤n:=by dsimp [n];have:=Nat.le_mul_of_pos_left N (Nat.two_pow_pos H);omega
    obtain ⟨c,memb,j,bound,afford⟩:=run n big
    have eq : seed+m*r+2^d*m*(z+2^H*N)=seed+m*(r+2^d*n):=by dsimp [n];ring
    have loss:=fail N;dsimp only at loss;rw [eq] at loss
    obtain ⟨l,u⟩:=loss c memb
    have cp : 0<c:=by
      obtain ⟨_,_,dp,fp,bp⟩:=WalletHardSixForms.raw (seed+m*(r+2^d*n))
      simp only [List.mem_cons,List.not_mem_nil,or_false] at memb
      rcases memb with rfl|rfl|rfl <;> assumption
    rcases afford with cheap|cheap
    · exact (not_lt_of_ge ((l j bound).trans (price_lower (pos_iter cp j)))) cheap
    · exact (not_lt_of_ge ((u j bound).trans (price_lower (pos_iter (by omega : 0<9*c-1) j)))) cheap
  intro late
  have os : Odd (3^39*m):=(show Odd (3^39:ℕ) by decide +kernel).mul odd
  obtain ⟨r,rb,w,run⟩:=WalletSuffixKernel.residue (X seed+280) (3^39*m) 2115 os
  refine ⟨r,rb.trans_le (Nat.pow_le_pow_right (by decide) late),0,2181,?_⟩
  intro n _
  let t:=seed+m*(r+2^d*n)
  have ready : 2^2115∣X t+280:=by
    refine ⟨w+(3^39*m)*(2^(d-2115)*n),?_⟩
    rw [←run (2^(d-2115)*n)]
    have cut : 2^d=2^2115*2^(d-2115):=by rw [←pow_add,show 2115+(d-2115)=d by omega]
    dsimp [t,X];rw [cut];ring
  exact ⟨other t,by simp [t],2181,le_rfl,Or.inl ((price_upper (pos_iter (WalletHardSixForms.raw t).2.2.2.1 2181)).trans_lt (low_middle t ready).2)⟩
#print axioms fixed
#print axioms low_middle
#print axioms exact_depth
end CollatzConjecture.WalletSixArmThreshold
