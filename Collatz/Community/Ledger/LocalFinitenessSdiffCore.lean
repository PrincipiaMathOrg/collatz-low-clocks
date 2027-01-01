import Collatz.Community.Ledger.LocalFinitenessInter2Core

/- Staged slice (lean-b2bb26e34e40): capped difference sum bound.
   NOT established: extrapolation, stock_floor/positive_period, attained F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessSdiffCore
open CollatzConjecture.LocalFinitenessSumCore
theorem capped_sdiff_le {fee0 q cap : ℝ} {s t : Finset ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ s \ t, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s \ t, fee0 * q ^ k ≤ s.card * cap := by
  have h := capped_sum_le_card_mul hs
  have hc : (s \ t).card ≤ s.card := Finset.card_le_card Finset.sdiff_subset
  have hc' : ((s \ t).card : ℝ) ≤ s.card := by exact_mod_cast hc
  calc ∑ k ∈ s \ t, fee0 * q ^ k ≤ (s \ t).card * cap := h
    _ ≤ s.card * cap := mul_le_mul_of_nonneg_right hc' hcap
theorem sdiff_package {fee0 q cap : ℝ} {s t : Finset ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ s \ t, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ s \ t, fee0 * q ^ k ≤ s.card * cap := capped_sdiff_le hcap hs
end CollatzConjecture.LocalFinitenessSdiffCore
