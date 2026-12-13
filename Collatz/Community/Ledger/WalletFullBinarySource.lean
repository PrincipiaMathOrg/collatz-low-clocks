import Collatz.Community.Ledger.WalletFullBudget
import Collatz.Community.Ledger.WalletDirectSource
namespace CollatzConjecture.WalletFullBinarySource
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)
open WalletFullBinary (buyer)
theorem exclude {e w : ℕ} (h : parent e=buyer w) (hit : w%64=59) : ¬Source e :=
  WalletDirectSource.exclude h (WalletTwinDigit.six hit)
theorem original {e w : ℕ} (h : parent e=buyer w) (hit : WalletFullBinaryCost.Good w) :
    ¬Source e ∧ ∃ u, 0<u ∧ WalletSuffixKernel.M*u<buyer w ∧
      shortcutStep^[2155] (buyer w)=u ∧ shortcutStep^[2155] (9*buyer w-1)=u := by
  obtain ⟨u,up,cost,lo,hi⟩:=WalletFullBudget.values hit
  exact ⟨WalletDirectSource.exclude h (lo.trans hi.symm),u,up,cost,lo,hi⟩
#print axioms original
end CollatzConjecture.WalletFullBinarySource
