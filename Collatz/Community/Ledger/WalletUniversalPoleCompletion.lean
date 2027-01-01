import Collatz.Community.Ledger.WalletUniversalPoleRow
import Collatz.Community.Ledger.WalletPoleFullCylinder
import Collatz.Community.Ledger.WalletPoleTerminalPrices
import Collatz.Community.Ledger.WalletFivePolePurchases
namespace CollatzConjecture.WalletUniversalPoleCompletion
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open WalletUniversalPoleRow (sheet sound least_terminal)
theorem sale (g k : ℕ) (room : 2*g≤k) :
    ∃ a, a<3^k*3^36 ∧ ∀ t, ∃ D,
      let B:=1+9*(a+3^k*3^36*t)
      0<D ∧ D%9=1 ∧ old D=K*D ∧ 2^g*D<B ∧
      shortcutStep^[5+k+44] D=B ∧ shortcutStep^[5+k+44] (9*D-1)=9*B-1 := by
  obtain ⟨a,small,all⟩:=WalletPoleFullCylinder.cylinder sound least_terminal g k (by change 0+2*g≤k;omega)
  refine ⟨a,small,?_⟩
  intro t
  obtain ⟨v,gain,lo,hi⟩:=all t
  let D:=7498827933589810+38474110879137792*v
  have fee:=WalletPoleTerminalPrices.unit_26 (399+2048*v)
  rw [show 3139339460914+18786186952704*(399+2048*v)=D by dsimp [D];ring] at fee
  have native : D%2304=2098 := by dsimp [D];omega
  refine ⟨D,?_,?_,WalletFivePolePurchases.native native fee,gain,lo,hi⟩ <;> dsimp [D] <;> omega
#print axioms sale
end CollatzConjecture.WalletUniversalPoleCompletion
