import Collatz.Community.Ledger.WalletSparseWindowCriterion532
import Collatz.Community.Ledger.WalletSinglePaths
import Collatz.Community.Ledger.WindowPairCoverage

namespace CollatzConjecture.WalletSparseCollatz532

open TriplingNineStackedThree (Bottom)

/-- The distant-window Collatz equivalence with both certificate hypotheses supplied. -/
theorem exists_criterion (H : ℕ → ℕ) (hH : ∀ B, 0 < B → Bottom B → B ≤ H B) :
    WalletSparseWindowCriterion532.Conclusion H :=
  WalletSparseWindowCriterion532.exists_criterion_of_window_paths
    WindowPairCoverage.bottom_window WalletSinglePaths.cover H hH

#print axioms exists_criterion

end CollatzConjecture.WalletSparseCollatz532
