import Mathlib
import Collatz.Community.Ledger.CycleConvergent

/-!
# The wrap invariant `K (S - K log₂ 3) ≤ 1/(3 log 2)` for cycles with `m ≥ K²`

Same cycle data as `CycleLinearFormMinBound` (`K = A.card`, `S = ∑ e`, `m` a lower bound).

* `mul_sub_le` : `K (S - K log₂ 3) ≤ K² / (3 m log 2)` for every cycle.
* `mul_sub_le_of_sq_le` : if `K² ≤ m` then `K (S - K log₂ 3) ≤ 1 / (3 log 2)`.
* `wrap_le` : if moreover `S = r p` and `K = r q`, then `r² q (p - q log₂ 3) ≤ 1/(3 log 2)`.

With `convergent_of_sq_le` (`p/q` a convergent): a cycle with `m ≥ K²` lives on a convergent
`p/q` with `q (p - q log₂ 3) ≤ 1/(3 log 2) = 0.4809…`, and wraps at most
`r ≤ (3 log 2 · q (p - q log₂ 3))^(-1/2)` times around it.
-/

namespace CollatzConjecture.CycleConvergentWrap

open Finset Real CollatzConjecture.CycleLinearFormMinBound CollatzConjecture.CycleConvergent

variable {A : Finset ℕ} {f e : ℕ → ℕ} {m : ℕ}

theorem mul_sub_le (hne : A.Nonempty) (hm : 0 < m) (hmin : ∀ x ∈ A, m ≤ x)
    (hmap : ∀ x ∈ A, f x ∈ A) (hinj : Set.InjOn f A)
    (hstep : ∀ x ∈ A, 3 * x + 1 = 2 ^ (e x) * f x) :
    (A.card : ℝ) * (((∑ x ∈ A, e x : ℕ) : ℝ) - A.card * Real.logb 2 3)
      ≤ (A.card : ℝ) ^ 2 / (3 * m * Real.log 2) := by
  have hK : (0 : ℝ) < A.card := by exact_mod_cast hne.card_pos
  have h := ratio_sub_le hne hm hmin hmap hinj hstep
  have hid : (A.card : ℝ) * (((∑ x ∈ A, e x : ℕ) : ℝ) - A.card * Real.logb 2 3)
      = (A.card : ℝ) ^ 2 * (((∑ x ∈ A, e x : ℕ) : ℝ) / A.card - Real.logb 2 3) := by
    field_simp
  rw [hid, div_eq_mul_one_div ((A.card : ℝ) ^ 2)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem mul_sub_le_of_sq_le (hne : A.Nonempty) (hmin : ∀ x ∈ A, m ≤ x)
    (hsq : A.card ^ 2 ≤ m)
    (hmap : ∀ x ∈ A, f x ∈ A) (hinj : Set.InjOn f A)
    (hstep : ∀ x ∈ A, 3 * x + 1 = 2 ^ (e x) * f x) :
    (A.card : ℝ) * (((∑ x ∈ A, e x : ℕ) : ℝ) - A.card * Real.logb 2 3)
      ≤ 1 / (3 * Real.log 2) := by
  have hKn : 0 < A.card := hne.card_pos
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hsq
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq' : ((A.card : ℝ)) ^ 2 ≤ m := by exact_mod_cast hsq
  calc _ ≤ (A.card : ℝ) ^ 2 / (3 * m * Real.log 2) := mul_sub_le hne hm hmin hmap hinj hstep
    _ ≤ (m : ℝ) / (3 * m * Real.log 2) := by gcongr
    _ = 1 / (3 * Real.log 2) := by field_simp

theorem wrap_le (hne : A.Nonempty) (hmin : ∀ x ∈ A, m ≤ x) (hsq : A.card ^ 2 ≤ m)
    (hmap : ∀ x ∈ A, f x ∈ A) (hinj : Set.InjOn f A)
    (hstep : ∀ x ∈ A, 3 * x + 1 = 2 ^ (e x) * f x)
    {r p q : ℕ} (hS : ∑ x ∈ A, e x = r * p) (hKq : A.card = r * q) :
    (r : ℝ) ^ 2 * q * ((p : ℝ) - q * Real.logb 2 3) ≤ 1 / (3 * Real.log 2) := by
  have h := mul_sub_le_of_sq_le hne hmin hsq hmap hinj hstep
  rw [hS, hKq] at h
  push_cast at h
  calc _ = ((r : ℝ) * q) * ((r : ℝ) * p - (r * q) * Real.logb 2 3) := by ring
    _ ≤ _ := h

end CollatzConjecture.CycleConvergentWrap
