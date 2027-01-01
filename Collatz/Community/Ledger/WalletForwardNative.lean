import Collatz.Community.Ledger.WalletForwardCountSound
import Collatz.Community.Ledger.WalletCalledSisterCore
namespace CollatzConjecture.WalletForwardNative
open WalletWholeCalledExit (B O Y)
open WalletCalledSisterCore (L)
open private iter from Collatz.Community.Ledger.WalletWholeCalledExit
local notation "T" =>shortcutStep

theorem reaches {j v : ℕ} (below : ∀ n,0<n → n≤2*B v → ReachesOne n)
    (hit : T^[j] (Y v)≤2*B v) :
    ReachesOne (O v) ∧ ReachesOne (9*O v-1) ∧ ReachesOne (9*B v-1) :=by
  have pos : 0<T^[j] (Y v) :=by
    by_contra! zero
    have cut:=WalletTwoPlacePrice.lower j (Y v)
    rw [Nat.eq_zero_of_le_zero zero,Nat.mul_zero] at cut
    exact (show 0<3^WalletInverseSquare.oddMoves (Y v) j*Y v by unfold Y;positivity).not_ge cut
  have target:ReachesOne (Y v) :=(iter j _).mpr (below _ pos hit)
  have lower:ReachesOne (L v) :=below _ (by unfold L;omega) (by unfold L B;omega)
  refine ⟨(iter 26 _).mpr (by rwa [(WalletCalledSisterCore.arms v).1]),?_,?_⟩
  · exact (iter 26 _).mpr (by rwa [(WalletWholeCalledExit.common v).2])
  · exact (iter 27 _).mpr (by rwa [(WalletWholeCalledExit.common v).1])

#print axioms reaches
end CollatzConjecture.WalletForwardNative
