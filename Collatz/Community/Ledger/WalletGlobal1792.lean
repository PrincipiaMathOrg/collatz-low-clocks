import Collatz.Community.Ledger.WalletGlobal1792Core
import Collatz.Community.Ledger.WalletH1AdditiveTariff
namespace CollatzConjecture.WalletGlobal1792
open OriginalMarkedOwner (tariff)
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 2500
theorem coefficient (b : ℕ) : tariff b≤2^1792*b :=
  WalletGlobal1792Core.coefficient Row314TwoFamilyIndependentPointed.fee
    (Row314TwoFamilyPrice.protected_tariff _ _ _ _ _).bounded b
#print axioms coefficient
end CollatzConjecture.WalletGlobal1792
