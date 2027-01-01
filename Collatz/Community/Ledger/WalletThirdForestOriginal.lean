import Collatz.Community.Ledger.WalletThirdForest
import Collatz.Community.Ledger.WalletChartOriginalEvery
namespace CollatzConjecture.WalletThirdForestOriginal
open WalletThirdShell (row threshold)
open WalletThirdTree (V)
open WalletThirdLoopBook (book)
open WalletCriticalSampleCheck (axis)
open WalletCriticalBookPrices (idx)
open WalletLadderWords (C)
open Row314PrepaidFrontier (old)
open Row314PaidCrossed (PaidCrossed)
theorem purchase (b:Bool) (l:List ℕ) (valid:∀w∈l,w∈book) (g R:ℕ)
    (hit:3^(threshold b+92*l.length+2*g)∣V b l R):
    (∃n:ℕ,2^(7+g)*old (C n)<old (axis (row b) R)) ∧
    PaidCrossed old (idx (row b) R) ∧ ¬Row314ResidualBuyerRank.Source (idx (row b) R):=by
  obtain ⟨i,e,n,raw,lo,hi⟩:=WalletThirdTree.whole b l valid R g hit
  have neq:row b≠.k24:=by cases b <;> decide
  obtain ⟨small,bought⟩:=WalletChartOriginalEvery.original raw (fun z=>(neq z).elim) lo hi
  exact ⟨⟨n,small⟩,bought,fun src=>src.crossed bought⟩
#print axioms purchase
end CollatzConjecture.WalletThirdForestOriginal
