import Collatz.Community.Ledger.WalletUpperSharpSpine
import Collatz.Community.Ledger.Lower16DutyCutoff
namespace CollatzConjecture.WalletHardSharpSpine
open Lower16DutyEndpoints (X b z)
open WalletSuffixKernel (M)
open private cycle from Collatz.Community.Ledger.WalletUpperSharpSpine
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
set_option maxHeartbeats 130000
set_option exponentiation.threshold 18000
set_option maxRecDepth 20000
def C : ℕ:=2^50
def P : ℕ:=3^30
def delta : ℕ:=1962335807919742
def R : ℕ:=10408
def a (t : ℕ):=243*X t-197
def lo (t : ℕ):=9*X t-7
def hi (t : ℕ):=2187*X t-1777
def Head (h t w : ℕ):=a t=2^h*w
theorem link (t : ℕ) : C*a t=P*b t+delta :=by
  dsimp [C,a,P,b,z,delta,X,Lower16SiblingPaths.B,NativeUpperPathAPI.value];omega
theorem affine (seed k : ℕ) : a (seed+k)=a seed+3^44*k :=by
  dsimp [a,X];omega
theorem arms (t : ℕ) : 27*lo t=8+a t ∧ hi t+4=9*a t :=by
  dsimp [lo,hi,a,X];omega
theorem large (t : ℕ) : 0<b t ∧ t≤b t ∧ a t≤b t :=by
  have range:=(Lower16DutyCutoff.range t).1;dsimp [a,X] at *;omega
end CollatzConjecture.WalletHardSharpSpine
