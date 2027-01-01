import Collatz.Community.Ledger.Row314SingleChargedComparison
import Collatz.Community.Ledger.Row314RepeatedChargedMerger

namespace CollatzConjecture.Row314InfiniteWordOriginal
open Row314SingleChargedComparison (X Y Merger Donation)

/-- A single physical settlement pays the selected original buyer at all its guards. -/
theorem selected (s : ℕ) (ready : Merger (X s) ∨ Donation (X s))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (Row314RegisteredCarryCharts.buyer s)) :
    ThreeLowPairRank.Q P (Row314RegisteredCarryCharts.buyer s) := by
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*s) _ inv below
  intro h t address phase
  have eq : t=s := by omega
  subst t
  rcases ready with merge | gift
  · apply Or.inl
    apply Or.inl
    rw [address]
    exact (Row314SingleChargedComparison.merger_iff s).mp merge
  · exact Row314RunOneSourceOriginalClient.funded_of_witness address
      (Row314RunOneSourceOriginalClient.selected_stock s)
      ((Row314SingleChargedComparison.donation_iff s).mp gift)

/-- For every number of repeated returns there is a full original-buyer progression.
The charge selector and both physical ports refer to the same parameter. -/
theorem all_depths (n : ℕ) : ∃ i, ∀ k,
    let s := i+2^(18+11*n)*k
    Row314SingleChargedComparison.Issued (X s) ∧
    shortcutStep^[18+11*n] (X s)=shortcutStep^[18+11*n] (Y (X s)) ∧
    ∀ {P : ℕ → Prop}, (∀ a, P a ↔ P (shortcutStep a)) →
      Row314CommonRank.Below Row314CriticalOriginal.old P (Row314RegisteredCarryCharts.buyer s) →
        ThreeLowPairRank.Q P (Row314RegisteredCarryCharts.buyer s) := by
  obtain ⟨i,both⟩ := Row314RepeatedChargedMerger.all_depths n 107049617 387420489 (by decide +kernel)
  refine ⟨i,fun k => ?_⟩
  exact ⟨(Row314SingleChargedComparison.issued_iff _).mpr ⟨_,rfl⟩,both k,
    fun inv below => selected _ (Or.inl ⟨_,both k⟩) inv below⟩

#print axioms selected
#print axioms all_depths
end CollatzConjecture.Row314InfiniteWordOriginal
