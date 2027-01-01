import Collatz.Community.Ledger.WalletRowPositive
import Collatz.Community.Ledger.WalletRowOriginalPrice
namespace CollatzConjecture.WalletRowReceiptDelay
open WalletWholeCalledExit (O)
open WalletRowWindow (banned window)
open Row314CommonRank (Paid parent)
open OriginalMarkedOwner (tariff)
open WalletBoundedPaid (Bounded)
def Delay (v : ℕ) :=Paid tariff (O v/288) ∧ ¬Bounded tariff (O v/288) 32

theorem delay {v : ℕ} (receipt : WalletRowPositive.Receipt v)
    (checked : window (banned v) 32 (9*O v) 32 (9*O v-1)=true) : Delay v :=by
  have addr:parent (O v/288)=O v :=by unfold O parent;omega
  obtain ⟨hit,lo,hi⟩:=receipt
  have price:tariff (O v)=O v :=(WalletCalledSister.price v hit).2.1
  exact ⟨WalletCalledSister.buy addr hit lo hi,
    WalletRowRaw.bounded addr (by decide) checked WalletRowOriginalPrice.physical
      WalletRowOriginalPrice.rates price (WalletRowOriginalPrice.expensive v price)⟩

theorem delay68 : Delay WalletRowWindow.v68 :=delay WalletRowPositive.joins68 WalletRowRaw.raw68
theorem delay112 : Delay WalletRowWindow.v112 :=delay WalletRowPositive.joins112 WalletRowRaw.raw112
theorem delay182 : Delay WalletRowWindow.v182 :=delay WalletRowPositive.joins182 WalletRowRaw.raw182
theorem delay196 : Delay WalletRowWindow.v196 :=delay WalletRowPositive.joins196 WalletRowRaw.raw196
theorem delay272 : Delay WalletRowWindow.v272 :=delay WalletRowPositive.joins272 WalletRowRaw.raw272
theorem delay368 : Delay WalletRowWindow.v368 :=delay WalletRowPositive.joins368 WalletRowRaw.raw368
theorem delay496 : Delay WalletRowWindow.v496 :=delay WalletRowPositive.joins496 WalletRowRaw.raw496
#print axioms delay
#print axioms delay496
end CollatzConjecture.WalletRowReceiptDelay
