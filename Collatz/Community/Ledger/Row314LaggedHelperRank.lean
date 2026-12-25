import Collatz.Community.Ledger.Row314ResidualBuyerRank

namespace CollatzConjecture.Row314LaggedHelperRank
/-! For m-37552d5d3855 (n-1fa22e3332, n-e56eb8c744): when a lagged helper is cheaper
than its Live caller at the landed residual rank. -/
open Row314ResidualBuyerRank (Live rank live_facts off_source)
open Row314ExternalBudget (previous)
open Row314CertifiedBudgetRank (Supports weight)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- Exact descent criterion for a non-Live helper at a Live caller,
    for the landed residual rank. -/
theorem rank_lt_iff {b c : ℕ} (live : Live b) (off : ¬Live c) :
    rank c < rank b ↔ (previous c < previous b ∨ Supports previous c (previous b)) := by
  classical
  constructor
  · intro h
    by_cases d : previous c < previous b
    · exact Or.inl d
    · exact Or.inr ((Row314CertifiedBudgetRank.purchase_iff (M:=fun c => ¬Live c)
        (not_not_intro live) off d).mp h)
  · rintro (h|h)
    · have cap := Row314CertifiedBudgetRank.ceiling previous (fun c => ¬Live c) c
      have top := Row314CertifiedBudgetRank.at_protected (W:=previous) (M:=fun c => ¬Live c)
        (not_not_intro live)
      change weight previous (fun c => ¬Live c) c < weight previous (fun c => ¬Live c) b
      omega
    · exact off_source live off h

/-- Size alone buys a helper only with the full linear slack of the landed price:
    a helper below 2^-4096 of a Live caller is always cheaper. -/
theorem small_helper {b c : ℕ} (live : Live b) (small : 2^4096*c < b) : rank c < rank b := by
  classical
  have h1 := (live_facts live).1
  have floor : b ≤ previous b :=
    Row314PrepaidRank.physical (Row314BatchMixedPrice.physical Extra h1)
  have price : previous c ≤ 2^4096*c := Row314GlobalLinearPrice.rank_price c
  have cap := Row314CertifiedBudgetRank.ceiling previous (fun c => ¬Live c) c
  have top := Row314CertifiedBudgetRank.at_protected (W:=previous) (M:=fun c => ¬Live c)
    (not_not_intro live)
  change weight previous (fun c => ¬Live c) c < weight previous (fun c => ¬Live c) b
  omega

#print axioms rank_lt_iff
#print axioms small_helper
end CollatzConjecture.Row314LaggedHelperRank
