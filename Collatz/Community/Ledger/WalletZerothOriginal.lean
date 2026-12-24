import Collatz.Community.Ledger.WalletZerothPurchase
import Collatz.Community.Ledger.WalletCalledSister
namespace CollatzConjecture.WalletZerothOriginal
open WalletZerothSource (C v)
open WalletWholeCalledExit (Y O)
open OriginalMarkedOwner (tariff)

theorem fee (n : ℕ) : tariff (C n)=C n :=by
  have ready : RayPackedStock.Ready 170422476850 61917364224 :=
    RayPackedStock.interior .b41472_31204Path 16 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  rw [WalletZerothSource.ticket]
  obtain ⟨fl,row,nr,_⟩:=ready (1270748566650+35184372088832*n)
  exact WalletLastPivotRank.stock_floor row nr fl

theorem owner {n U : ℕ} (h : Y (v n)+112=2^199*U) : tariff (O (v n))=O (v n) :=
  (WalletCalledSister.price _ (WalletCalledSisterCore.foot _ (WalletZerothPurchase.unit_phase h))).2.1

theorem bounded {n U V t : ℕ} (head : Y (v n)+112=2^199*U)
    (shell : 3^130*U=5+2^(240+t)*V) :
    WalletBoundedPaid.Bounded tariff (O (v n)/288) (504+t) :=
  WalletZerothPurchase.bounded tariff (fee n).le (owner head).ge head shell
#print axioms fee
#print axioms bounded
end CollatzConjecture.WalletZerothOriginal
