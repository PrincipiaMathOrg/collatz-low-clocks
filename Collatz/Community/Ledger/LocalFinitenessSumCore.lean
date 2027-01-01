import Collatz.Community.Ledger.LocalFinitenessCardCore

/- Local finiteness (lean-b2bb26e34e40), staged eighth slice.
   Capped-sum layer over the landed card core: the sum of
   capped fees over any finset of capped indices is at most
   card times cap, hence at most N times cap at the first
   uncapped index N (for nonnegative cap). NOT established
   here: extrapolation, stock_floor / positive_period
   instantiation, or attained F in situ. Collatz is not
   proved. -/

namespace CollatzConjecture.LocalFinitenessSumCore

open CollatzConjecture.LocalFinitenessCardCore

/-- Capped fee sum over a finset is at most card * cap. -/
theorem capped_sum_le_card_mul {fee0 q cap : ℝ}
    {s : Finset ℕ}
    (hs : ∀ k ∈ s, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s, fee0 * q ^ k ≤ s.card * cap := by
  calc ∑ k ∈ s, fee0 * q ^ k
      ≤ ∑ _k ∈ s, cap := Finset.sum_le_sum hs
  _ = s.card * cap := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Capped fee sum is at most N * cap at the first
    uncapped index, for nonnegative cap. -/
theorem capped_sum_le_N_mul {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 1 < q) (hcap : 0 ≤ cap) :
    ∃ N : ℕ, cap < fee0 * q ^ N ∧
      ∀ s : Finset ℕ,
        (∀ k ∈ s, fee0 * q ^ k ≤ cap) →
        ∑ k ∈ s, fee0 * q ^ k ≤ N * cap := by
  obtain ⟨N, hN, hcard⟩ := capped_finset_card_le hf hq
  refine ⟨N, hN, fun s hs => ?_⟩
  calc ∑ k ∈ s, fee0 * q ^ k ≤ s.card * cap :=
        capped_sum_le_card_mul hs
  _ ≤ N * cap := by
        have h := hcard s hs
        have h' : (s.card : ℝ) ≤ N := by exact_mod_cast h
        nlinarith

/-- Package: card and sum bounds at the same index. -/
theorem sum_package {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 1 < q) (hcap : 0 ≤ cap) :
    ∃ N : ℕ, cap < fee0 * q ^ N ∧
      ∀ s : Finset ℕ,
        (∀ k ∈ s, fee0 * q ^ k ≤ cap) →
        s.card ≤ N ∧
        ∑ k ∈ s, fee0 * q ^ k ≤ N * cap := by
  obtain ⟨N, hN, hsub⟩ := capped_subset_range hf hq
  refine ⟨N, hN, fun s hs => ⟨?_, ?_⟩⟩
  · have hss : s ⊆ Finset.range N := by
      intro k hk
      exact hsub (hs k hk)
    calc s.card ≤ (Finset.range N).card :=
          Finset.card_le_card hss
    _ = N := Finset.card_range N
  · calc ∑ k ∈ s, fee0 * q ^ k ≤ s.card * cap :=
          capped_sum_le_card_mul hs
    _ ≤ N * cap := by
          have hss : s ⊆ Finset.range N := by
            intro k hk
            exact hsub (hs k hk)
          have h : s.card ≤ N := by
            calc s.card ≤ (Finset.range N).card :=
                  Finset.card_le_card hss
            _ = N := Finset.card_range N
          have h' : (s.card : ℝ) ≤ N := by exact_mod_cast h
          nlinarith

end CollatzConjecture.LocalFinitenessSumCore
