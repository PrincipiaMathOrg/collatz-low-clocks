import Collatz.Community.Ledger.WalletTwoPlaceDonor
import Collatz.Community.Ledger.WalletCalledSister
namespace CollatzConjecture.WalletTwoPlaceOriginal
open WalletWholeCalledExit (O)
open WalletCalledSisterCore (D F)
open WalletTwoPlaceDonor (Pair Active)
open Row314CommonRank (Paid)
open OriginalMarkedOwner (tariff)
open PairedWalk (Sparse)

def Receipt (v : ℕ) := tariff (D v)=D v ∧ tariff (O v)=O v ∧ D v<O v ∧
  Pair v ∧ Paid tariff (O v/288)

theorem pays {v : ℕ} (act : Active v) (meet : Pair v) : Receipt v :=by
  obtain ⟨dp,op,fee⟩:=WalletCalledSister.price v (WalletTwoPlaceDonor.genuine act)
  exact ⟨dp,op,fee,meet,WalletTwoPlaceDonor.buys meet (by rwa [dp,op])⟩

theorem almost_all {r s : ℕ} (pos : 0<s) (all : ∀ t,Active (r+s*t)) :
    Sparse (fun t=>¬Receipt (r+s*t)) :=by
  apply (WalletTwoPlaceDonor.sparse r s pos).subset
  intro t fail meet
  exact fail (pays (all t) meet)

#print axioms pays
#print axioms almost_all
end CollatzConjecture.WalletTwoPlaceOriginal
