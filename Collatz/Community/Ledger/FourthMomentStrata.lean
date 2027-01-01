import Mathlib

namespace CollatzConjecture.FourthMomentStrata

/-- Fourth-moment strata identity for residue counts `N : ι → ℕ` over a
finite index set.  With falling-factorial strata
`F₄ = Σ N(N-1)(N-2)(N-3)`, `F₃ = Σ N(N-1)(N-2)`, `F₂ = Σ N(N-1)` and
diagonal `P = Σ N`, the exact identity is
`Σ N⁴ = F₄ + 6F₃ + 7F₂ + P`, from the pointwise identity
`n⁴ = n(n-1)(n-2)(n-3) + 6n(n-1)(n-2) + 7n(n-1) + n` over `ℤ`
(truncated subtraction makes the `ℕ` form need the integer lift below).
Identifying `N` with limit-tree residue counts at depth `τ`, and any
fourth-moment allowance, are explicit consumer hypotheses. -/

theorem pointwise_int (n : ℤ) :
    n ^ 4 = n * (n - 1) * (n - 2) * (n - 3)
      + 6 * (n * (n - 1) * (n - 2)) + 7 * (n * (n - 1)) + n := by
  ring

/-- The strata identity over `ℤ` for any finite family of counts. -/
theorem strata_identity {ι : Type*} (s : Finset ι) (N : ι → ℤ) :
    ∑ a ∈ s, (N a) ^ 4
      = (∑ a ∈ s, N a * (N a - 1) * (N a - 2) * (N a - 3))
        + 6 * (∑ a ∈ s, N a * (N a - 1) * (N a - 2))
        + 7 * (∑ a ∈ s, N a * (N a - 1))
        + ∑ a ∈ s, N a := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => pointwise_int (N a)

/-- Diagonal lower bound: `Σ N⁴ ≥ P` for natural counts, since `n ≤ n⁴`. -/
theorem diagonal_le {ι : Type*} (s : Finset ι) (N : ι → ℕ) :
    ∑ a ∈ s, N a ≤ ∑ a ∈ s, (N a) ^ 4 := by
  apply Finset.sum_le_sum
  intro a _
  rcases Nat.eq_zero_or_pos (N a) with h | h
  · simp [h]
  · calc N a = (N a) ^ 1 := (pow_one _).symm
      _ ≤ (N a) ^ 4 := Nat.pow_le_pow_right h (by norm_num)

/-- `H_P` diagonal implication, abstract form: if the fourth moment is at
most an allowance `A` (the consumer's `3C(3/2)^τ` bound at `K = 2τ/5`,
supplied as the explicit hypothesis `hallow`), then the diagonal count
`P = Σ N` is at most `A`. -/
theorem diagonal_le_allowance {ι : Type*} (s : Finset ι) (N : ι → ℕ)
    (A : ℕ) (hallow : ∑ a ∈ s, (N a) ^ 4 ≤ A) :
    ∑ a ∈ s, N a ≤ A :=
  le_trans (diagonal_le s N) hallow

/-- Rational allowance form: `P ≤ 3C(3/2)^τ` from a fourth-moment bound
of the same shape, with `C, τ` explicit. -/
theorem diagonal_le_threeC {ι : Type*} (s : Finset ι) (N : ι → ℕ)
    (C : ℚ) (τ : ℕ)
    (hallow : (∑ a ∈ s, (N a) ^ 4 : ℚ) ≤ 3 * C * (3 / 2) ^ τ) :
    (∑ a ∈ s, N a : ℚ) ≤ 3 * C * (3 / 2) ^ τ := by
  have h := diagonal_le s N
  have hq : (∑ a ∈ s, N a : ℚ) ≤ (∑ a ∈ s, (N a) ^ 4 : ℚ) := by
    exact_mod_cast h
  exact le_trans hq hallow

/-- Off-diagonal excess is exactly the strata contribution:
`Σ N⁴ - P = F₄ + 6F₃ + 7F₂` over `ℤ`. -/
theorem excess_eq_strata {ι : Type*} (s : Finset ι) (N : ι → ℤ) :
    (∑ a ∈ s, (N a) ^ 4) - ∑ a ∈ s, N a
      = (∑ a ∈ s, N a * (N a - 1) * (N a - 2) * (N a - 3))
        + 6 * (∑ a ∈ s, N a * (N a - 1) * (N a - 2))
        + 7 * (∑ a ∈ s, N a * (N a - 1)) := by
  rw [strata_identity]
  ring

end CollatzConjecture.FourthMomentStrata
