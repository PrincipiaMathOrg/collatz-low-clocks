import Mathlib
import Collatz.Community.Ledger.Gap45DecodeLink
import Collatz.Community.Ledger.Gap45OmSumBounds
import Collatz.Community.Ledger.Gap45PairUpperBound

/-! Sharpness of the Gap45 complement upper bound (companion).
For the shifted consecutive complement c i = k + i the gap-43
complement sum equals (2/3)^k * (2^43 - 1) exactly, so the
upper bound in Gap45PairUpperBound.complement_sum_upper is
best possible for every starting offset k = c 0.
K-identification and B_t scan identification NOT proved.
Nothing here proves S-cover Below, persistence, or Collatz. -/

namespace CollatzConjecture.Gap45ComplementSharp

open CollatzConjecture.Gap45OmSumBounds
open CollatzConjecture.Gap45PairUpperBound

/-- Exact complement sum for shifted consecutive positions. -/
theorem complement_sum_shift (k : ℕ) :
    (∑ i ∈ Finset.range 43,
        (3 : ℚ) ^ ((i : ℤ) - ((k + i : ℕ) : ℤ)) * 2 ^ (k + i))
      = (2 / 3 : ℚ) ^ k * (2 ^ 43 - 1) := by
  rw [← sum_two_pow 43, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [complement_term i (k + i), pow_add, div_pow, div_pow]
  field_simp

/-- The complement upper bound is attained, hence sharp. -/
theorem complement_sum_upper_sharp (k : ℕ) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ c 0 = k ∧
      (∑ i ∈ Finset.range 43,
          (3 : ℚ) ^ ((i : ℤ) - (c i : ℤ)) * 2 ^ (c i))
        = (2 / 3 : ℚ) ^ (c 0) * (2 ^ 43 - 1) := by
  refine ⟨fun i => k + i, ?_, by simp, ?_⟩
  · intro a b hab
    simp only
    omega
  · simp only
    exact complement_sum_shift k

end CollatzConjecture.Gap45ComplementSharp
