import Collatz.Community.Ledger.Lower16SiblingPaths
import Collatz.Community.Ledger.Original54HeightOneBook
namespace CollatzConjecture.Lower16DutyEndpoints
open NativeUpperPathAPI (value Q)
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
open Lower16SiblingPaths (B)
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 4096
def z (t : ℕ):=23184+2^20*t
def X (t : ℕ):=89603608130323343+3^39*t
def b (t : ℕ):=value B (z t)
theorem large (t : ℕ) : X t<b t :=by dsimp [X,b,B,z,value];omega
theorem lower (t : ℕ) : shortcutStep^[50] (b t)=9*X t-7 :=by
  have form : b t=119067685936454094994+5385144351531158470656*t :=by dsimp [b,B,z,value];omega
  have target : 9*X t-7=806432473172910080+36472996377170786403*t :=by dsimp [X];omega
  rw [form,target]
  exact lift (i:=50) (j:=0) (b:=119067685936454094994) (n:=806432473172910080) (bs:=5385144351531158470656) (ns:=36472996377170786403) (by decide +kernel) t
theorem upper (t : ℕ) : shortcutStep^[50] (9*b t-1)=2187*X t-1777 :=by
  have form : 9*b t-1=1071609173428086854945+48466299163780426235904*t :=by dsimp [b,B,z,value];omega
  have target : 2187*X t-1777=195963090981017149364+8862938119652501095929*t :=by dsimp [X];omega
  rw [form,target]
  exact lift (i:=50) (j:=0) (b:=1071609173428086854945) (n:=195963090981017149364) (bs:=48466299163780426235904) (ns:=8862938119652501095929) (by decide +kernel) t
#print axioms lower
#print axioms upper
end CollatzConjecture.Lower16DutyEndpoints
