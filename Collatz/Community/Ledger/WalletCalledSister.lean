import Collatz.Community.Ledger.WalletCalledSisterCore
import Collatz.Community.Ledger.WalletLastPivotRank
import Collatz.Community.Ledger.OriginalMarkedOwner
namespace CollatzConjecture.WalletCalledSister
open WalletWholeCalledExit (B O Y)
open WalletCalledSisterCore (D F L M Z)
open Row314CommonRank (parent Paid)
open OriginalMarkedOwner (tariff)
open Row314FootRank (Foot)
theorem price (v : ℕ) (hit : Foot (F v)) : tariff (D v)=D v ∧ tariff (O v)=O v ∧ D v<O v :=by
  obtain ⟨donor,owner,lt⟩:=WalletCalledSisterCore.prices v hit
  refine ⟨WalletLastPivotRank.stock_floor (by unfold D;omega) ?_ (.inl (.inl donor)),
    WalletLastPivotRank.stock_floor (by unfold O;omega) ?_ (.inl (.inl owner)),lt⟩
  · unfold Row314OwnThreeFourFive.Raised D;omega
  · unfold Row314OwnThreeFourFive.Raised O;omega
theorem buy {h v : ℕ} (address : parent h=O v) (hit : Foot (F v))
    (lo : Row314SmallerTransfers.Meets (L v) (M v)) (hi : Row314SmallerTransfers.Meets (Y v) (Z v)) :
    Paid tariff h :=by
  have ⟨dp,op,lt⟩:=price v hit
  exact WalletCalledSisterCore.buy address (by rwa [dp,op]) lo hi
theorem buy_below {h v : ℕ} (address : parent h=O v) (hit : Foot (F v))
    (below : ∀ n,0<n → n≤2*B v → ReachesOne n) (hi : Row314SmallerTransfers.Meets (Y v) (Z v)) :
    Paid tariff h :=by
  have ⟨dp,op,lt⟩:=price v hit
  exact WalletCalledSisterCore.buy_below address (by rwa [dp,op]) below hi
#print axioms price
#print axioms buy
#print axioms buy_below
end CollatzConjecture.WalletCalledSister
