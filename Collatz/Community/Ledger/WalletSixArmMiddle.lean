import Collatz.Community.Ledger.WalletSixArmTailBudget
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
theorem low_middle (t : ℕ) (ready : 2^2115∣X t+280) :
    M*shortcutStep^[2184] (9*donor t-1)<b t ∧ M*shortcutStep^[2181] (other t)<b t :=by
  obtain ⟨u,low,bound⟩:=low_middle_cost t ready
  have upper:=join (j:=69) (k:=2115) (x:=9*donor t-1) (y:=middle t) (u:=u) (WalletHardSixForms.du t) low
  have lower:=join (j:=66) (k:=2115) (x:=other t) (y:=middle t) (u:=u) (WalletHardSixForms.fl t) low
  exact ⟨(congrArg (fun x=>M*x<b t) upper).mpr bound,(congrArg (fun x=>M*x<b t) lower).mpr bound⟩
def last (x : ℕ) :=10+288*((196609*x-11)/288)
theorem price_lower {x : ℕ} (positive : 0<x) : floorRate*x≤actualRate*last x :=by
  rw [Nat.mul_assoc];apply Nat.mul_le_mul_left
  unfold last;omega
theorem price_upper {x : ℕ} (positive : 0<x) : actualRate*last x≤M*x :=by
  change _ ≤ (actualRate*196609)*x
  rw [Nat.mul_assoc];apply Nat.mul_le_mul_left
  unfold last;omega
private theorem step_pos (n : ℕ) (p : 0<n) : 0<shortcutStep n :=by
  unfold shortcutStep;split_ifs with e
  · obtain ⟨k,h⟩:=e;omega
  · omega
private theorem pos_iter {x : ℕ} (p : 0<x) (k : ℕ) : 0<shortcutStep^[k] x :=by
  induction k with
  | zero=>exact p
  | succ k ih=>rw [Function.iterate_succ_apply'];exact step_pos _ ih
#print axioms low_middle

end CollatzConjecture.WalletSixArmThreshold
