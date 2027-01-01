import Collatz.Community.Ledger.Row314BoardT31SparseDescent
import Collatz.Community.Ledger.Row314BoardM331ExactPrice

namespace CollatzConjecture.Row314BoardT31SparseDescentClient
open Row314BoardPrefixRepresentatives (buyer markedIndex)
open Row314CrossedFloorBatchCriterion (weight)
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)

/-- Earlier original Sparse comparisons for the rooted predicate suffice for
the original marked-address purchase for every invariant predicate. -/
theorem physical {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (s : ℕ)
    (earlier : ∀ c, 0<c → TriplingMersenneSupport.S c → Residual4 c →
      500*V c < 211*buyer (markedIndex s) → TriplingAgreementBelowWith V ReachesOne c →
      TriplingOneFamilySparseRequests.Q ReachesOne c)
    (below : Row314CommonRank.Below weight P (buyer (markedIndex s))) :
    ThreeLowPairRank.Q P (buyer (markedIndex s)) := by
  apply Row314BoardM331ExactPrice.physical inv s _ below
  apply Or.inl
  apply Row314BoardT31SparseDescent.issuer_of_sparse_prefix
  intro c cp sc r small low
  apply earlier c cp sc r _ low
  unfold Row314BoardT31SparseDescent.buyer at small
  unfold buyer markedIndex
  omega

#print axioms physical
end CollatzConjecture.Row314BoardT31SparseDescentClient
