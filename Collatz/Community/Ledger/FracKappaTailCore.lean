import Mathlib
/-!
# FRAC-p count/kappa tail: Markov + dyadic assembly core
Pool-exhaustion claim of critic-parked lean-bc9d785930c5.
Maintainer steer: average/density statement, gives Q at no
single caller, not a link to Remaining ReachesOne. This file
proves only the generic finite Markov count bound and dyadic
geometric tail assembly. No FRAC-p/kappa identification, no
UF-mix input, and neither open step is established.
-/
namespace CollatzConjecture.FracKappaTailCore

/-- Finite Markov count: t * #{x in s | t <= f x} <= sum f. -/
theorem markov_count {α : Type*} (s : Finset α) (f : α → ℕ) (t : ℕ) :
    t * (s.filter (fun x => t ≤ f x)).card ≤ ∑ x ∈ s, f x := by
  calc t * (s.filter (fun x => t ≤ f x)).card
      = ∑ _x ∈ s.filter (fun x => t ≤ f x), t := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ s.filter (fun x => t ≤ f x), f x := by
        apply Finset.sum_le_sum
        intro x hx
        exact (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x ∈ s, f x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x _ _ => Nat.zero_le _)

/-- Dyadic exact sum: sum_{k<n} (1/2)^k = 2 - 2*(1/2)^n. -/
theorem dyadic_sum_eq (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 / 2 : ℚ) ^ k) = 2 - 2 * (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem dyadic_sum_lt_two (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 / 2 : ℚ) ^ k) < 2 := by
  rw [dyadic_sum_eq]
  have hpos : (0 : ℚ) < (1 / 2) ^ n := by positivity
  linarith

/-- Kappa tail assembly interface: if each dyadic shell
contributes at most C*(1/2)^k, the total over n shells is
at most 2*C. -/
theorem kappa_tail_assembly {C : ℚ} (hC : 0 ≤ C) (n : ℕ)
    (shell : ℕ → ℚ) (h : ∀ k, shell k ≤ C * (1 / 2) ^ k) :
    (∑ k ∈ Finset.range n, shell k) ≤ 2 * C := by
  calc (∑ k ∈ Finset.range n, shell k)
      ≤ ∑ k ∈ Finset.range n, C * (1 / 2 : ℚ) ^ k :=
        Finset.sum_le_sum (fun k _ => h k)
    _ = C * (∑ k ∈ Finset.range n, (1 / 2 : ℚ) ^ k) := by
        rw [Finset.mul_sum]
    _ ≤ C * 2 := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact le_of_lt (dyadic_sum_lt_two n)
    _ = 2 * C := by ring

/-- Count form: if t > 0 and sum f <= B then the count of
x with t <= f x is at most B / t in integer form t*count<=B. -/
theorem count_le_of_sum_le {α : Type*} (s : Finset α) (f : α → ℕ)
    {t B : ℕ} (hB : (∑ x ∈ s, f x) ≤ B) :
    t * (s.filter (fun x => t ≤ f x)).card ≤ B :=
  le_trans (markov_count s f t) hB

end CollatzConjecture.FracKappaTailCore
