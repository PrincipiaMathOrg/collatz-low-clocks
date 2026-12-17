import Collatz.Community.Ledger.WalletTwoPlaceExamples
import Collatz.Community.Ledger.WalletCalledSister
namespace CollatzConjecture.WalletTwoPlaceExampleFees
open WalletTwoPlaceExamples
open WalletWholeCalledExit (O)
open WalletCalledSisterCore (D)
open Row314CommonRank (Paid parent)
open OriginalMarkedOwner (tariff)

theorem funded {v : ℕ} (q : Witness v) : tariff (D v)=D v ∧ tariff (O v)=O v ∧
    D v<O v ∧ Paid tariff (O v/288) := by
  obtain ⟨dl,ol,lt⟩:=WalletCalledSister.price v q.2.1
  exact ⟨dl,ol,lt, buys q (by rwa [dl,ol])⟩

#print axioms funded
end CollatzConjecture.WalletTwoPlaceExampleFees
