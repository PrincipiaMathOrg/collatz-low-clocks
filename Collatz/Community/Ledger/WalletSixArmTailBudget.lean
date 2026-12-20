import Collatz.Community.Ledger.WalletSixArmTailArithmetic
namespace CollatzConjecture.WalletSixArmThreshold
open Lower16DutyEndpoints (X b)
open WalletHardDonorBase (donor)
open WalletHardChainBase (other)
open WalletHardSixForms (middle)
open WalletSuffixKernel (M)
open WalletSixArmBarrier (floorRate)
open OriginalEvenIntervalPrice (actualRate)
set_option exponentiation.threshold 14000
set_option maxRecDepth 5000
set_option maxHeartbeats 450000
private theorem generic (g t : ℕ) (cheap : 3*M<2*(81*2^g)*1328) (ready : 2^g∣X t+280) :
    ∃ u, shortcutStep^[g] (middle t)=u ∧ M*u<b t :=by
  have md:=WalletHardSixForms.mid t
  have cop : (2^g).Coprime 81:=(show Nat.Coprime 2 81 by decide).pow_left _
  have dm : 2^g∣81*middle t :=by rw [md];exact ready
  obtain ⟨u,eq⟩:=cop.dvd_of_dvd_mul_left dm
  have low : shortcutStep^[g] (middle t)=u :=by
    exact (congrArg (shortcutStep^[g]) eq).trans (Lower16DoublePurchase.halves g u)
  have bound : M*u<b t :=affordable (g:=g) (x:=X t) (by dsimp [X];omega)
    (Lower16DutyCutoff.range t).1 ((congrArg (81*·) eq.symm).trans md) cheap
  exact ⟨u,low,bound⟩

theorem low_middle_cost (t : ℕ) (ready : 2^2115∣X t+280) :
    ∃ u, shortcutStep^[2115] (middle t)=u ∧ M*u<b t :=
  generic 2115 t (by decide +kernel) ready

end CollatzConjecture.WalletSixArmThreshold
