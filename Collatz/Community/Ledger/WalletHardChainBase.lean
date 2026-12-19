import Collatz.Community.Ledger.WalletHardDonorWords
namespace CollatzConjecture.WalletHardChainBase
open Lower16DutyEndpoints (b z)
open NativeUpperPathAPI (value)
open Lower16SiblingPaths (F)
open WalletHardDonorBase (donor)
open WalletHardSharpSpine (Head)
open private address from Collatz.Community.Ledger.WalletHardDonorBase
set_option maxHeartbeats 350000
set_option maxRecDepth 15000
def other (t : ℕ):=value F (z t)
theorem at28 {t w : ℕ} (head : Head 28 t w) :
    shortcutStep^[94] (other t)=1+3^7*w ∧ shortcutStep^[94] (9*other t-1)=2+3^11*w :=by
  obtain ⟨n,et,ew⟩:=address head
  have l : other t=69137122354291969856961817618+2^94*(9*n) :=by rw [et];dsimp [other,F,z,value];omega
  have r : 9*other t-1=622234101188627728712656358561+2^94*(81*n) :=by rw [et];dsimp [other,F,z,value];omega
  rw [r,l,shortcutIterate_add_pow,shortcutIterate_add_pow,ew,
    show shortcutStep^[94] 69137122354291969856961817618=835282125915189031915084 by decide +kernel,
    show shortcutSlope 94 69137122354291969856961817618=239299329230617529590083 by decide +kernel,
    show shortcutStep^[94] 622234101188627728712656358561=67657852199130311585121725 by decide +kernel,
    show shortcutSlope 94 622234101188627728712656358561=2153693963075557766310747 by decide +kernel];constructor <;> ring
#print axioms at28
end CollatzConjecture.WalletHardChainBase
