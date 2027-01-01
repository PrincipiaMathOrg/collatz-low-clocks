import Collatz.Community.Ledger.LocalFinitenessUnion2Core

/- Staged slice (lean-b2bb26e34e40): capped intersection sum bound.
   NOT established: extrapolation, stock_floor/positive_period, attained F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessInter2Core
open CollatzConjecture.LocalFinitenessSumCore
theorem capped_inter_le {fee0 q cap : ℝ} {s t : Finset ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ s ∩ t, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s ∩ t, fee0 * q ^ k ≤ s.card * cap := by
  have h := capped_sum_le_card_mul hs
  have hc : (s ∩ t).card ≤ s.card := Finset.card_le_card Finset.inter_subset_left
  have hc' : ((s ∩ t).card : ℝ) ≤ s.card := by exact_mod_cast hc
  calc ∑ k ∈ s ∩ t, fee0 * q ^ k ≤ (s ∩ t).card * cap := h
    _ ≤ s.card * cap := mul_le_mul_of_nonneg_right hc' hcap
theorem inter_package {fee0 q cap : ℝ} {s t : Finset ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ s ∩ t, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s ∩ t, fee0 * q ^ k ≤ s.card * cap := capped_inter_le hcap hs
end CollatzConjecture.LocalFinitenessInter2Core
