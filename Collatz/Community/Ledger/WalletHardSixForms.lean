import Collatz.Community.Ledger.WalletHardDonorBase
import Collatz.Community.Ledger.WalletHardChainBase
namespace CollatzConjecture.WalletHardSixForms
open Lower16DutyEndpoints (X b z)
open WalletHardDonorBase (donor)
open WalletHardChainBase (other)
set_option maxRecDepth 18000
set_option maxHeartbeats 220000
def middle (t : ℕ):=(X t+280)/81
theorem mid (t : ℕ) : 81*middle t=X t+280 :=by dsimp [middle,X];omega
theorem dl (t : ℕ) : shortcutStep^[69] (donor t)=2187*X t-1777 :=by
  have val : donor t=117465078765566910610+2^69*(9*t) :=by dsimp [donor,Lower16SiblingPaths.D,z,NativeUpperPathAPI.value];omega
  rw [val,shortcutIterate_add_pow,show shortcutStep^[69] 117465078765566910610=195963090981017149364 by decide +kernel,show shortcutSlope 69 117465078765566910610=984770902183611232881 by decide +kernel]
  dsimp [X];omega
theorem du (t : ℕ) : shortcutStep^[69] (9*donor t-1)=middle t :=by
  have val : 9*donor t-1=1057185708890102195489+2^69*(81*t) :=by dsimp [donor,Lower16SiblingPaths.D,z,NativeUpperPathAPI.value];omega
  rw [val,shortcutIterate_add_pow,show shortcutStep^[69] 1057185708890102195489=1106217384324983 by decide +kernel,show shortcutSlope 69 1057185708890102195489=617673396283947 by decide +kernel]
  dsimp [middle,X];omega
theorem fl (t : ℕ) : shortcutStep^[66] (other t)=middle t :=by
  have val : other t=14683134845695863826+2^66*(9*t) :=by dsimp [other,Lower16SiblingPaths.F,z,NativeUpperPathAPI.value];omega
  rw [val,shortcutIterate_add_pow,show shortcutStep^[66] 14683134845695863826=1106217384324983 by decide +kernel,show shortcutSlope 66 14683134845695863826=5559060566555523 by decide +kernel]
  dsimp [middle,X];omega
theorem fu (t : ℕ) : shortcutStep^[66] (9*other t-1)=X t :=by
  have val : 9*other t-1=132148213611262774433+2^66*(81*t) :=by dsimp [other,Lower16SiblingPaths.F,z,NativeUpperPathAPI.value];omega
  rw [val,shortcutIterate_add_pow,show shortcutStep^[66] 132148213611262774433=89603608130323343 by decide +kernel,show shortcutSlope 66 132148213611262774433=50031545098999707 by decide +kernel]
  dsimp [X];omega
theorem positive (t : ℕ) : 361≤X t ∧ b t≤1329*X t :=by
  constructor
  · dsimp [X];omega
  · exact (Lower16DutyCutoff.range t).2
theorem raw (t : ℕ) : b t≤16*(donor t) ∧ b t≤16*(other t) ∧ 0<donor t ∧ 0<other t ∧ 0<b t :=by
  dsimp [b,donor,other,z,Lower16SiblingPaths.B,Lower16SiblingPaths.D,Lower16SiblingPaths.F,NativeUpperPathAPI.value];omega
#print axioms dl
#print axioms du
#print axioms fl
#print axioms fu
end CollatzConjecture.WalletHardSixForms
