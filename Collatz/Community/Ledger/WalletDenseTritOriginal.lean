import Collatz.Community.Ledger.WalletDenseTritConsensus
import Collatz.Community.Ledger.WalletCalledSister
import Collatz.Community.Ledger.WalletRowOriginalPrice
namespace CollatzConjecture.WalletDenseTritOriginal
open WalletDenseTritUpper (C)
open WalletDenseTritVector (Joined)
open WalletWholeCalledExit (Y O B)
open OriginalMarkedOwner (tariff)
open Row314CommonRank (Paid)
theorem fee (n:ℕ) : tariff (C n)=C n :=by
  have ready:RayPackedStock.Ready 170422476850 61917364224:=
    RayPackedStock.interior .b41472_31204Path 16 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  obtain ⟨fl,row,nr,_⟩:=ready n
  exact WalletLastPivotRank.stock_floor row nr fl

theorem every (h v0 H:ℕ) :
    ∃ a≥H,∀ t bits suffix bound:ℕ,∃ v≥bound,v≡v0 [MOD 3^h] ∧
    ∃ U V n, Y v+112=2^199*U ∧ 3^130*U=5+2^(240+t)*V ∧ V≡suffix [MOD 2^bits] ∧
      C n<B v ∧ Joined v n t (a+(2*a+256)-206) ∧ Paid tariff (O v/288) :=
  WalletDenseTritPaid.every tariff (fun n=>(fee n).le) (fun v=>WalletRowOriginalPrice.physical _) h v0 H
#print axioms fee
#print axioms every
end CollatzConjecture.WalletDenseTritOriginal
