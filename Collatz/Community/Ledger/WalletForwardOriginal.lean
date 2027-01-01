import Collatz.Community.Ledger.WalletForwardNative
import Collatz.Community.Ledger.WalletCalledSister
namespace CollatzConjecture.WalletForwardOriginal
open WalletWholeCalledExit (B O Y)
open WalletCalledSisterCore (F)
open Row314CommonRank (Paid parent)
open OriginalMarkedOwner (tariff)
open OriginalSmallOrdinaryDonor (pin)
local notation "T" =>shortcutStep

theorem paid {j v : ℕ} (active : Row314FootRank.Foot (F v)) (high : 50≤v)
    (below : ∀ n,0<n → n≤2*B v → ReachesOne n) (hit : T^[j] (Y v)≤2*B v) :
    Paid tariff (O v/288) :=by
  have addr : parent (O v/288)=O v :=by unfold parent O;omega
  obtain ⟨lo,hi,_⟩:=WalletForwardNative.reaches below hit
  have cheap : tariff pin<tariff (O v) :=by
    rw [OriginalMarkedOwner.donor_price,(WalletCalledSister.price v active).2.1]
    unfold pin O;omega
  apply Or.inr;apply Or.inr;apply Or.inl
  exact OriginalSmallOrdinaryDonor.price (by change tariff pin<tariff (parent (O v/288));rwa [addr])
    (by change ReachesOne (parent (O v/288));rwa [addr])
    (by change ReachesOne (9*parent (O v/288)-1);rwa [addr])

#print axioms paid
end CollatzConjecture.WalletForwardOriginal
