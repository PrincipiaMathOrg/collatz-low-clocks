import Collatz.Community.Ledger.WalletNestedRank
import Collatz.Community.Ledger.WalletChartFullOriginal
namespace CollatzConjecture.WalletChartRemainder
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (rank)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
theorem pays {P:ℕ→Prop} (inv:Inv P) {x:ℕ} (hit:WalletChartFullOriginal.Guard x):
    Below rank P x→Q P x:=(Row314CriticalHead.step inv x).mp (WalletChartFullOriginal.pay inv hit)
def Remaining (P:ℕ→Prop):=∀h,(∃j c m,Row314FilteredPairs.Filtered h j c m) →
    (∀t,parent h=Row314Ray29Transfer.B t→¬Row314Ray29Starts.Covered t ∧ ¬Row314Ray29Pivots.Covered t ∧ ¬Ray29SecondTransfer.Hit t ∧ ¬WalletRay29NewResidue.Fresh t ∧ ¬WalletRay29CatalogTransfer.Hit t) →
    ¬(WalletOddCriticalFrontier.Hit (parent h) ∨ WalletPumpedStrictFrontier.Guard (parent h) ∨ WalletNestedRank.Guard (parent h) ∨ WalletChartFullOriginal.Guard (parent h))→Below rank P (parent h)→Q P (parent h)
theorem reduce {P:ℕ→Prop} (inv:Inv P):WalletNestedRank.Remaining P↔Remaining P:=by
  constructor
  · intro prior h filt prev nohit
    apply prior h filt prev
    intro old
    rcases old with a | b | c
    · exact nohit (Or.inl a)
    · exact nohit (Or.inr (Or.inl b))
    · exact nohit (Or.inr (Or.inr (Or.inl c)))
  · intro next h filt prev old
    by_cases hit:WalletChartFullOriginal.Guard (parent h)
    · exact pays inv hit
    · apply next h filt prev
      intro fresh
      rcases fresh with a | b | c | d
      · exact old (Or.inl a)
      · exact old (Or.inr (Or.inl b))
      · exact old (Or.inr (Or.inr c))
      · exact hit d
theorem open_steps_iff:(NoNontrivialCycle ∧ NoDivergentOrbit)↔Remaining ReachesOne:=
  WalletNestedRank.open_steps_iff.trans (reduce OneFamilyChainEndToEnd.reachesOne_shortcut_invariant)
#print axioms open_steps_iff
end CollatzConjecture.WalletChartRemainder
