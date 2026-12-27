import Mathlib
/-! # Wrap corrected prof decomposition: generic core
Pool-exhaustion claim of critic-parked lean-02673969b03e.
Critic steer: averaged ballot lane, no written chain from
an average to every orbit. Only generic wrap/decomposition
identities. No prof identification, no pointwise transfer,
neither open step established. -/
namespace CollatzConjecture.WrapProfDecompCore

/-- Wrap correction: (a + b) - b = a. -/
theorem wrap_correct (a b : ℤ) : (a + b) - b = a := by ring

/-- Profile decomposition splits over disjoint blocks. -/
theorem prof_split (s t : Finset ℕ) (h : Disjoint s t)
    (f : ℕ → ℝ) :
    ∑ i ∈ s ∪ t, f i = (∑ i ∈ s, f i) + ∑ i ∈ t, f i :=
  Finset.sum_union h

/-- Wrapped residue lies in range. -/
theorem wrap_mem_range (a n : ℕ) (hn : 0 < n) :
    a % n < n := Nat.mod_lt a hn

/-- Decomposition into wrap plus quotient reconstructs. -/
theorem wrap_decomp (a n : ℕ) :
    n * (a / n) + a % n = a := Nat.div_add_mod a n

/-- Average does not give every orbit. -/
theorem average_not_every_orbit :
    ((0 : ℝ) + 2) / 2 = ((1 : ℝ) + 1) / 2 ∧ (0 : ℝ) ≠ 1 := by
  norm_num

end CollatzConjecture.WrapProfDecompCore
