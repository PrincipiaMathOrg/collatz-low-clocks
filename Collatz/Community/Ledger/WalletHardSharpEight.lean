import Collatz.Community.Ledger.WalletHardSharpArms
namespace CollatzConjecture.WalletHardSharpSpine
set_option maxHeartbeats 80000
theorem base {x y : ℕ} (val : 27*x=8+2^8*y) : shortcutStep^[8] x=1+y :=by
  have congr : 27*x ≡ 27*152 [MOD 256] :=by
    change (27*x)%256=(27*152)%256
    rw [val];change (8+256*y)%256=8;rw [Nat.add_mul_mod_self_left]
  have rem : x%256=152:=congr.cancel_left_of_coprime (by decide : Nat.Coprime 256 27)
  let k:=x/256
  have ex : x=152+256*k :=by have q:=Nat.mod_add_div x 256;rw [rem] at q;exact q.symm
  have ey : y=16+27*k :=by omega
  have h : x=152+2^8*k :=ex
  rw [h,shortcutIterate_add_pow,show shortcutStep^[8] 152=17 by decide +kernel,show shortcutSlope 8 152=27 by decide +kernel,ey]
  ring
end CollatzConjecture.WalletHardSharpSpine
