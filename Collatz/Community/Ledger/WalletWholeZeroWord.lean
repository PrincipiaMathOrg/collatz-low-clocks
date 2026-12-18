import Collatz.Community.Ledger.WalletWholeZeroFront
namespace CollatzConjecture.WalletWholePairZero
open WalletWholeH1 (b low high)
open WalletSuffixKernel (M)
open private baseSix from Collatz.Community.Ledger.WalletWholeH1
set_option maxRecDepth 6500
set_option maxHeartbeats 550000
set_option exponentiation.threshold 10000
theorem generic (q g : ℕ) (u : ℕ) (eq : 81*low q+266=2^(g+10)*u) :
    0<u ∧ shortcutStep^[g+16] (b q)=u ∧ shortcutStep^[g+16] (9*b q-1)=u :=by
  have vp : 0<u:=by by_contra! no;rw [show u=0 by omega,Nat.mul_zero] at eq;omega
  have ee : 81*low q+266=1024*(2^g*u):=eq.trans (by rw [pow_add];ring)
  obtain ⟨z,zp,l,r⟩:=front (q:=q) ⟨2^g*u,ee⟩
  have mid : z=2^g*u:=Nat.eq_of_mul_eq_mul_left (by decide : 0<1024) (zp.trans ee)
  have tailword : shortcutStep^[g] z=u:=(congrArg (shortcutStep^[g]) mid).trans (Lower16DoublePurchase.halves g u)
  exact ⟨vp,join (j:=16) (k:=g) (x:=b q) (y:=z) (z:=u) l tailword,
    join (j:=16) (k:=g) (x:=9*b q-1) (y:=z) (z:=u) r tailword⟩
end CollatzConjecture.WalletWholePairZero
