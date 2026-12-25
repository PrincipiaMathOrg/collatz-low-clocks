import Collatz.Community.Ledger.WalletFullBinaryCost
import Collatz.Community.Ledger.WalletTwinDigit
namespace CollatzConjecture.WalletFullBudget
open WalletFullBinary (buyer small)
open WalletFullBinaryCost (Good)
open WalletSuffixKernel (M)
set_option exponentiation.threshold 8500
set_option maxRecDepth 6500
set_option maxHeartbeats 500000
private theorem word (w g u : ℕ) (eq : 9*small w+20=2^(g+6)*u) (room : M<73*2^(g+6)) :
    0<u ∧ M*u<buyer w ∧ shortcutStep^[g+36] (buyer w)=u ∧ shortcutStep^[g+36] (9*buyer w-1)=u:=by
  have up : 0<u:=by by_contra! no;rw [show u=0 by omega,Nat.mul_zero] at eq;omega
  have cut : 9*small w+20=64*(2^g*u):=eq.trans (by rw [pow_add];ring)
  obtain ⟨v,fee,l,h⟩:=WalletTwinDigit.raw (w:=w) ⟨2^g*u,cut⟩
  have shape:=Nat.eq_of_mul_eq_mul_left (by decide : 0<64) (fee.trans cut)
  have last:=(congrArg (shortcutStep^[g]) shape).trans (Lower16DoublePurchase.halves g u)
  have cap : 73*(9*small w+20) ≤ buyer w:=by dsimp [small,buyer];omega
  have cast : 73*2^(g+6)*u=73*(9*small w+20):=(Nat.mul_assoc ..).trans (congrArg (73*·) eq.symm)
  exact ⟨up,(Nat.mul_lt_mul_of_pos_right room up).trans_le (cast.le.trans cap),WalletWholePairZero.join (j:=36) (k:=g) l last,
    WalletWholePairZero.join (j:=36) (k:=g) h last⟩
theorem values {w : ℕ} (hit : Good w) :
    ∃ u,0<u ∧ M*u<buyer w ∧ shortcutStep^[2155] (buyer w)=u ∧ shortcutStep^[2155] (9*buyer w-1)=u:=by
  obtain ⟨u,eq⟩:=hit;have h:=word w 2119 u eq (by decide +kernel)
  rw [show 2119+36=2155 by decide] at h;exact ⟨u,h⟩
private theorem cells (e a m : ℕ) (mo : Odd m) :
    ∃ r<2^e,∀ n,2^e∣9*small (a+m*(r+2^e*n))+20:=by
  have os : Odd (129140163*m):=(show Odd (129140163:ℕ) by decide).mul mo
  obtain ⟨r,rb,u,all⟩:=WalletSuffixKernel.residue (9*small a+20) (129140163*m) e os
  refine ⟨r,rb,?_⟩;intro n;refine ⟨u+129140163*m*n,?_⟩
  rw [←all n];dsimp only [small];ring
theorem every (a m : ℕ) (mo : Odd m) : ∃ r<2^2125,∀ n,Good (a+m*(r+2^2125*n)):=cells 2125 a m mo
#print axioms values
end CollatzConjecture.WalletFullBudget
