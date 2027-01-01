import Collatz.Community.Ledger.LocalFinitenessSdiffCore

/- Staged slice (lean-b2bb26e34e40): capped insert sum bound.
   NOT established: extrapolation, stock_floor/positive_period, attained F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessInsertCore2
open CollatzConjecture.LocalFinitenessSumCore
theorem capped_insert_le {fee0 q cap : ℝ} {s : Finset ℕ} {a : ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ insert a s, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ insert a s, fee0 * q ^ k ≤ (s.card + 1 : ℕ) * cap := by
  have h := capped_sum_le_card_mul hs
  have hc : (insert a s).card ≤ s.card + 1 := Finset.card_insert_le a s
  have hc' : ((insert a s).card : ℝ) ≤ ((s.card + 1 : ℕ) : ℝ) := by exact_mod_cast hc
  calc ∑ k ∈ insert a s, fee0 * q ^ k ≤ (insert a s).card * cap := h
    _ ≤ ((s.card + 1 : ℕ) : ℝ) * cap := mul_le_mul_of_nonneg_right hc' hcap
theorem insert_package {fee0 q cap : ℝ} {s : Finset ℕ} {a : ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ insert a s, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ insert a s, fee0 * q ^ k ≤ (s.card + 1 : ℕ) * cap := capped_insert_le hcap hs
end CollatzConjecture.LocalFinitenessInsertCore2
