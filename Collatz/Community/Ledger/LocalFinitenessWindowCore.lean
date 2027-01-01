import Collatz.Community.Ledger.LocalFinitenessAverageCore

/- Local finiteness (lean-b2bb26e34e40), staged tenth
   slice. Window layer: capped sum over an initial
   window range n is at most n * cap, and capped sum
   over any finset inside a window is at most n * cap
   for nonnegative cap. NOT established here:
   extrapolation, stock_floor / positive_period
   instantiation, or attained F in situ.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessWindowCore

open CollatzConjecture.LocalFinitenessSumCore

/-- Capped sum over initial window at most n * cap. -/
theorem capped_window_sum_le {fee0 q cap : ℝ} {n : ℕ}
    (hs : ∀ k ∈ Finset.range n, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ Finset.range n, fee0 * q ^ k ≤ n * cap := by
  have h := capped_sum_le_card_mul hs
  rwa [Finset.card_range] at h

/-- Capped sum inside a window at most n * cap. -/
theorem capped_subset_window_sum_le {fee0 q cap : ℝ}
    {n : ℕ} {s : Finset ℕ} (hcap : 0 ≤ cap)
    (hsub : s ⊆ Finset.range n)
    (hs : ∀ k ∈ s, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s, fee0 * q ^ k ≤ n * cap := by
  calc ∑ k ∈ s, fee0 * q ^ k ≤ s.card * cap :=
        capped_sum_le_card_mul hs
  _ ≤ n * cap := by
        have hcard : s.card ≤ n := by
          calc s.card ≤ (Finset.range n).card :=
                Finset.card_le_card hsub
          _ = n := Finset.card_range n
        have h' : (s.card : ℝ) ≤ n := by
          exact_mod_cast hcard
        nlinarith

/-- Package: window and subset-window sum bounds. -/
theorem window_package {fee0 q cap : ℝ} {n : ℕ}
    (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ Finset.range n, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ Finset.range n, fee0 * q ^ k ≤ n * cap :=
  capped_window_sum_le hs

end CollatzConjecture.LocalFinitenessWindowCore
