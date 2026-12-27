import Collatz.Community.Ledger.WalletZerothCertifiedTable
import Collatz.Community.Ledger.WalletCalledSister
namespace CollatzConjecture.WalletZerothGateFees
open WalletZerothBook
open OriginalMarkedOwner (tariff)
theorem ready (j:Fin 4) : RayPackedStock.Ready (tickets.get j).1 (tickets.get j).2 :=by
  fin_cases j
  · exact RayPackedStock.interior .b41472_18610Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  · exact RayPackedStock.interior .b13824_12466Path 2 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  · exact RayPackedStock.interior .b41472_31204Path 16 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  · exact RayPackedStock.interior .b41472_21682Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
theorem fee (i:Fin 27) (n:ℕ) : tariff ((entry i).g.c n)=(entry i).g.c n :=by
  rw [ticket]
  obtain ⟨fl,row,nr,_⟩:=ready (entry i).gate ((entry i).first+(entry i).step*n)
  exact WalletLastPivotRank.stock_floor row nr fl
#print axioms fee
end CollatzConjecture.WalletZerothGateFees
