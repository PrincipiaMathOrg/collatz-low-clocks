import Collatz.Community.Ledger.Wallet286Priced
import Collatz.Community.Ledger.WalletH1AdditiveTariff
namespace CollatzConjecture.Wallet286OriginalPurchase
open WalletWholeCalledExit (O Y)
open Wallet286OriginalClocks (seed)
open OriginalMarkedOwner (tariff)

theorem bounded {v U V : ℕ} (h : ℕ) (head : Y v+112=2^199*U)
    (shell : 3^130*U=5+2^(240+2*(2^284*h))*V) (phase : V ≡ seed [MOD 2^286]) :
    WalletBoundedPaid.Bounded tariff (O v/288) (751+2*(2^284*h)) :=
  Wallet286Priced.bounded tariff (fun _ row=>WalletH1AdditiveTariff.cap557 row)
    (WalletRowOriginalPrice.physical _) h head shell phase

theorem paid {v U V : ℕ} (h : ℕ) (head : Y v+112=2^199*U)
    (shell : 3^130*U=5+2^(240+2*(2^284*h))*V) (phase : V ≡ seed [MOD 2^286]) :
    Row314CommonRank.Paid tariff (O v/288) :=
  (WalletBoundedPaid.exhaust _ _).mpr ⟨_,bounded h head shell phase⟩

#print axioms bounded
#print axioms paid
end CollatzConjecture.Wallet286OriginalPurchase
