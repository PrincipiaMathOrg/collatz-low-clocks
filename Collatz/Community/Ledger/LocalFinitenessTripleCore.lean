import Collatz.Community.Ledger.LocalFinitenessPairCore

/- Staged slice (lean-b2bb26e34e40): capped triple sum bound.
   NOT established: extrapolation, stock_floor/positive_period, attained F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessTripleCore
open CollatzConjecture.LocalFinitenessSumCore
theorem capped_triple_le {fee0 q cap : ℝ} {a b c : ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ ({a, b, c} : Finset ℕ), fee0 * q ^ k ≤ cap) :
    ∑ k ∈ ({a, b, c} : Finset ℕ), fee0 * q ^ k ≤ 3 * cap := by
  have h := capped_sum_le_card_mul hs
  have hc1 : (({a, b, c} : Finset ℕ).card) ≤ 3 := by
    calc (({a, b, c} : Finset ℕ).card) ≤ ({b, c} : Finset ℕ).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ 3 := by have := Finset.card_insert_le b {c}; simp at this ⊢; omega
  have hc : (({a, b, c} : Finset ℕ).card : ℝ) ≤ 3 := by exact_mod_cast hc1
  calc ∑ k ∈ ({a, b, c} : Finset ℕ), fee0 * q ^ k ≤ ({a, b, c} : Finset ℕ).card * cap := h
    _ ≤ 3 * cap := mul_le_mul_of_nonneg_right hc hcap
theorem triple_package {fee0 q cap : ℝ} {a b c : ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ ({a, b, c} : Finset ℕ), fee0 * q ^ k ≤ cap) :
    ∑ k ∈ ({a, b, c} : Finset ℕ), fee0 * q ^ k ≤ 3 * cap := capped_triple_le hcap hs
end CollatzConjecture.LocalFinitenessTripleCore
