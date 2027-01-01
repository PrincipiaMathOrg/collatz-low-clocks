import Collatz.Community.Ledger.LocalFinitenessSegmentCore

/- Local finiteness (lean-b2bb26e34e40), staged seventh slice.
   Cardinality layer over the landed segment core: capped
   indices lie below the first uncapped index, so any finite
   capped index set has card at most that index, and capped
   clocks are likewise bounded in number. NOT established
   here: the signed extrapolation, stock_floor /
   positive_period instantiation, or attained F in situ.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessCardCore

open CollatzConjecture.LocalFinitenessVisitCore
open CollatzConjecture.LocalFinitenessCapCore
open CollatzConjecture.LocalFinitenessSegmentCore

/-- Capped indices form a subset of range N for the first
    uncapped index N. -/
theorem capped_subset_range {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 1 < q) :
    ∃ N : ℕ, cap < fee0 * q ^ N ∧
      {k : ℕ | fee0 * q ^ k ≤ cap} ⊆ Finset.range N := by
  obtain ⟨N, hN, hbound⟩ := first_uncapped_bounds hf hq
  refine ⟨N, hN, fun k hk => ?_⟩
  simp only [Finset.coe_range, Set.mem_Iio]
  exact hbound k hk

/-- Any finset of capped indices has card at most the first
    uncapped index. -/
theorem capped_finset_card_le {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 1 < q) :
    ∃ N : ℕ, cap < fee0 * q ^ N ∧
      ∀ s : Finset ℕ,
        (∀ k ∈ s, fee0 * q ^ k ≤ cap) → s.card ≤ N := by
  obtain ⟨N, hN, hsub⟩ := capped_subset_range hf hq
  refine ⟨N, hN, fun s hs => ?_⟩
  have hss : s ⊆ Finset.range N := by
    intro k hk
    exact hsub (hs k hk)
  calc s.card ≤ (Finset.range N).card := Finset.card_le_card hss
  _ = N := Finset.card_range N

/-- Package: subset and card bound at the same index. -/
theorem card_package {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 1 < q) :
    ∃ N : ℕ, cap < fee0 * q ^ N ∧
      {k : ℕ | fee0 * q ^ k ≤ cap}.Finite ∧
      ∀ s : Finset ℕ,
        (∀ k ∈ s, fee0 * q ^ k ≤ cap) → s.card ≤ N := by
  obtain ⟨N, hN, hcard⟩ := capped_finset_card_le hf hq
  exact ⟨N, hN, capped_visits_finite hf hq, hcard⟩

end CollatzConjecture.LocalFinitenessCardCore
