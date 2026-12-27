import Collatz.Community.Ledger.WalletRayFortyDigit
namespace CollatzConjecture.WalletRayFortyZero
open WalletRayFortyTwoForms (B n)
open WalletSuffixKernel (M)
set_option exponentiation.threshold 8500
set_option maxRecDepth 7000
set_option maxHeartbeats 550000
theorem descend (R g u : ℕ) (head : 9*n R+20=2^(g+6)*u) :
    0<u ∧ shortcutStep^[g+36] (B R)=u ∧ shortcutStep^[g+36] (9*B R-1)=u :=by
  have up : 0<u:=by by_contra! no;rw [show u=0 by omega,Nat.mul_zero] at head;omega
  have cut : 9*n R+20=64*(2^g*u):=head.trans (by rw [pow_add];ring)
  obtain ⟨z,ze,l,h⟩:=front (R:=R) ⟨2^g*u,cut⟩
  have shape : z=2^g*u:=Nat.eq_of_mul_eq_mul_left (by decide : 0<64) (ze.trans cut)
  have dyn : shortcutStep^[g] z=u:=(congrArg (shortcutStep^[g]) shape).trans (Lower16DoublePurchase.halves g u)
  exact ⟨up,WalletWholePairZero.join (k:=g) (j:=36) (x:=B R) (y:=z) (z:=u) l dyn,
    WalletWholePairZero.join (k:=g) (j:=36) (x:=9*B R-1) (y:=z) (z:=u) h dyn⟩
end CollatzConjecture.WalletRayFortyZero
