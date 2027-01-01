import Collatz.Community.Ledger.WalletRayFortyNecFull
import Collatz.Community.Ledger.WalletRayFortySuffFull
namespace CollatzConjecture.WalletRayFortyUnique
open WalletRayFortyTwoForms (q B n)
open WalletWholePairDepth (Both)
open WalletCashSlope (tube)
open WalletRayFortyZero (Hit)
open WalletSixArmThreshold (price_upper last)
open OriginalEvenIntervalPrice (actualRate)
set_option exponentiation.threshold 8500
set_option maxRecDepth 6500
theorem fixed {d seed m : ℕ} (odd : Odd m) (lo : 2125 ≤ d) (hi : d ≤ 2126) :
    (∃ K H,∀ x,K ≤ x → Both (q (seed+2^d*m*x)) H) ↔ Hit seed :=⟨negcert odd hi,poscert lo⟩
#print axioms fixed
end CollatzConjecture.WalletRayFortyUnique
