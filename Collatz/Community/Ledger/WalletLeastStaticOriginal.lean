import Collatz.Community.Ledger.WalletLeastStaticPurchase
import Collatz.Community.Ledger.WalletLeastStaticTariffs
import Collatz.Community.Ledger.WalletRowOriginalPrice

namespace CollatzConjecture.WalletLeastStaticOriginal

open WalletWholeCalledExit (Y O)
open OriginalMarkedOwner (tariff)
local notation "T" => shortcutStep

theorem bounded111 {v U V t r : ℕ}
    (pos : 0 < V) (head : Y v + 112 = 2^199 * U)
    (shell : 3^130 * U = 5 + 2^(240+t) * V)
    (meet : T^[r] (3^(239+t)*V-1) = T^[r] (3^(128+t)*V-1)) :
    WalletBoundedPaid.Bounded tariff (O v / 288) ((465+t)+r) :=
  WalletLeastStaticPurchase.first tariff (fun s => (WalletLeastStaticTariffs.first_price s).le)
    (WalletRowOriginalPrice.physical _) pos head shell meet

theorem bounded132 {v U V t r : ℕ}
    (pos : 0 < V) (head : Y v + 112 = 2^199 * U)
    (shell : 3^130 * U = 5 + 2^(240+t) * V)
    (meet : T^[r] (3^(239+t)*V-1) = T^[r] (3^(107+t)*V-1)) :
    WalletBoundedPaid.Bounded tariff (O v / 288) ((465+t)+r) :=
  WalletLeastStaticPurchase.unit tariff (fun s => (WalletLeastStaticTariffs.unit_price s).le)
    (WalletRowOriginalPrice.physical _) pos head shell meet

#print axioms bounded111
#print axioms bounded132
end CollatzConjecture.WalletLeastStaticOriginal
