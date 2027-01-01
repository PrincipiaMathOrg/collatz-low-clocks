import Collatz.Community.Ledger.LocalFinitenessFilterCore

/- Staged slice (lean-b2bb26e34e40): capped union sum bound.
   NOT established: extrapolation, stock_floor/positive_period, attained F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessUnion2Core
open CollatzConjecture.LocalFinitenessSumCore
theorem capped_union_le {fee0 q cap : ℝ} {s t : Finset ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ s ∪ t, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s ∪ t, fee0 * q ^ k ≤ (s.card + t.card : ℕ) * cap := by
  have h := capped_sum_le_card_mul hs
  have hc : (s ∪ t).card ≤ s.card + t.card := Finset.card_union_le s t
  have hc' : ((s ∪ t).card : ℝ) ≤ ((s.card + t.card : ℕ) : ℝ) := by exact_mod_cast hc
  calc ∑ k ∈ s ∪ t, fee0 * q ^ k ≤ (s ∪ t).card * cap := h
    _ ≤ ((s.card + t.card : ℕ) : ℝ) * cap := mul_le_mul_of_nonneg_right hc' hcap
theorem union_package {fee0 q cap : ℝ} {s t : Finset ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ s ∪ t, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s ∪ t, fee0 * q ^ k ≤ (s.card + t.card : ℕ) * cap := capped_union_le hcap hs
end CollatzConjecture.LocalFinitenessUnion2Core
