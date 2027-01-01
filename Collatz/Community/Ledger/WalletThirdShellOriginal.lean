import Collatz.Community.Ledger.WalletThirdShell
import Collatz.Community.Ledger.WalletChartOriginalEvery
namespace CollatzConjecture.WalletThirdShellOriginal
open WalletThirdShell (row U threshold)
open WalletCriticalSampleCheck (axis)
open WalletCriticalBookPrices (idx)
open WalletLadderWords (C)
open Row314PrepaidFrontier (old)
open Row314PaidCrossed (PaidCrossed)
theorem purchase (b:Bool) (g R:ℕ) (hit:3^(threshold b+2*g) ∣ U b R):
    (∃n:ℕ,2^(7+g)*old (C n)<old (axis (row b) R)) ∧
    PaidCrossed old (idx (row b) R) ∧ ¬Row314ResidualBuyerRank.Source (idx (row b) R):=by
  obtain ⟨i,l,n,raw,lo,hi⟩:=WalletThirdShell.whole b g R hit
  have neq:row b≠.k24:=by cases b <;> decide
  obtain ⟨small,bought⟩:=WalletChartOriginalEvery.original raw (fun z=>(neq z).elim) lo hi
  exact ⟨⟨n,small⟩,bought,fun src=>src.crossed bought⟩
#print axioms purchase
end CollatzConjecture.WalletThirdShellOriginal
