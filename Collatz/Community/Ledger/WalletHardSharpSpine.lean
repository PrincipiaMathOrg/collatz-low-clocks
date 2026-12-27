import Collatz.Community.Ledger.WalletHardSharpLowerClock
import Collatz.Community.Ledger.WalletHardSharpEight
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
theorem upper_form {h t w : ℕ} (two : 2≤h) (head : Head h t w) :
    shortcutStep^[h+50] (9*b t-1)=3^h*w-1 :=by
  obtain ⟨d,ed⟩:=Nat.exists_eq_add_of_le two
  have ap : 0<a t :=by dsimp [a,X];omega
  have wp : 0<w :=by by_contra! none;rw [head,show w=0 by omega,Nat.mul_zero] at ap;omega
  have eq : hi t+4=4*(2^d*(9*w)) :=by rw [(arms t).2,head,ed,pow_add];ring
  have pos : 0<2^d*(9*w) :=Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have vals : hi t=2^2*(2^d*(9*w)-1) :=by norm_num;omega
  rw [show h+50=d+(2+50) by omega,Function.iterate_add_apply (m:=d) (n:=2+50),Function.iterate_add_apply (m:=2) (n:=50),Lower16DutyEndpoints.upper]
  change shortcutStep^[d] (shortcutStep^[2] (hi t))=_
  rw [vals,Lower16DoublePurchase.halves,signedFive_adaptive_odd_run _ _ (by omega : 0<9*w),ed,pow_add]
  congr 1;ring
#print axioms link
#print axioms lower_fit
#print axioms upper_form
end CollatzConjecture.WalletHardSharpSpine
