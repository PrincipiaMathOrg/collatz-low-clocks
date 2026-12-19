import Collatz.Community.Ledger.WalletRayFortyLimits
import Collatz.Community.Ledger.WalletRayFortyThreshold
namespace CollatzConjecture.WalletRayFortyUnique
open WalletRayFortyTwoForms (q B n)
open WalletWholePairDepth (Both)
open WalletCashSlope (tube)
open WalletRayFortyZero (Hit)
open WalletSixArmThreshold (price_upper last)
open OriginalEvenIntervalPrice (actualRate)
set_option exponentiation.threshold 8500
set_option maxRecDepth 6500
theorem move {g d k R seed m x u : ℕ} (eq : 9*n seed+20=2^g*u)
    (scaled : 2^d=2^g*k) (atR : R=seed+2^d*m*x) : 2^g∣9*n R+20:=by
  have affine : 9*n R+20=(9*n seed+20)+282429536481*(2^d*m*x):=by rw [atR]; dsimp only [n];ring
  exact ⟨u+282429536481*(k*m*x),affine.trans (by rw [eq,scaled];ring)⟩
end CollatzConjecture.WalletRayFortyUnique
