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
set_option maxRecDepth 3000
theorem affordable {g x u B rate : ℕ} (xp : 560≤x) (base : 1328*x≤B)
    (md : 81*(2^g*u)=x+280) (cheap : 3*rate<2*(81*2^g)*1328) : rate*u<B :=by
  apply Nat.lt_of_mul_lt_mul_left (a:=2*(81*2^g))
  calc
    _ = rate*(2*(81*(2^g*u))) :=by ring
    _ = rate*(2*(x+280)) :=by rw [md]
    _ ≤ rate*(3*x) :=Nat.mul_le_mul_left _ (by omega)
    _ = (3*rate)*x :=by ring
    _ < (2*(81*2^g)*1328)*x :=Nat.mul_lt_mul_of_pos_right cheap (by omega)
    _ ≤ _ :=by rw [Nat.mul_assoc (2*(81*2^g)) 1328];exact Nat.mul_le_mul_left _ base
theorem join {k j x y u : ℕ} (base : shortcutStep^[j] x=y)
    (tail : shortcutStep^[k] y=u) : shortcutStep^[k+j] x=u :=
  (Function.iterate_add_apply shortcutStep k j x).trans ((congrArg (shortcutStep^[k]) base).trans tail)

end CollatzConjecture.WalletSixArmThreshold
