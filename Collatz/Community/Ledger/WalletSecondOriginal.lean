import Collatz.Community.Ledger.WalletSecondReleasePurchase
import Collatz.Community.Ledger.WalletCalledSister
namespace CollatzConjecture.WalletSecondOriginal
open WalletSecondRelease (J K E)
open WalletWholeCalledExit (B O Y)
open WalletCalledSisterCore (F)
open Row314CommonRank (Paid parent)
open OriginalMarkedOwner (tariff)
open OriginalSmallOrdinaryDonor (pin)

theorem paid {t s v u w : ℕ} (active : Row314FootRank.Foot (F v)) (high : 50≤v)
    (below : ∀ h,0<h → h≤2*B v → ReachesOne h)
    (axis : Y v+112=2^(J t)*(3*u)) (exit2 : 3^(E t)*(3*u)=5+2^(K s)*w)
    (cell : (3^(39+2*s)*w)%256=147 ∨ (3^(39+2*s)*w)%256=185) :
    Paid tariff (O v/288) :=by
  have addr : parent (O v/288)=O v :=by unfold parent O;omega
  obtain ⟨lo,hi,_⟩:=WalletSecondReleasePurchase.funded below axis exit2 cell
  have cheap : tariff pin<tariff (O v) :=by
    rw [OriginalMarkedOwner.donor_price,(WalletCalledSister.price v active).2.1]
    unfold pin O;omega
  apply Or.inr;apply Or.inr;apply Or.inl
  exact OriginalSmallOrdinaryDonor.price (by change tariff pin<tariff (parent (O v/288));rwa [addr])
    (by change ReachesOne (parent (O v/288));rwa [addr])
    (by change ReachesOne (9*parent (O v/288)-1);rwa [addr])

#print axioms paid
end CollatzConjecture.WalletSecondOriginal
