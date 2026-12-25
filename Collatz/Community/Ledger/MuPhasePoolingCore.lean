import Mathlib
/-!
# Mu phase permutation + D pooling: generic core
Pool-exhaustion claim of critic-parked lean-a7a4fd1cc72f.
Critic steer: averaged lane; an average/density bound gives
no statement at every Source parent B=82+576u.
This file proves only generic phase-permutation invariance
of finite sums and D-weighted pooling bounds/identities.
No mu/xi phase identification, no unavoidable alignment for
the actual system, no pointwise chain, neither open step.
-/
namespace CollatzConjecture.MuPhasePoolingCore

/-- A phase permutation preserves the total mass. -/
theorem phase_perm_sum {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : Fin n → ℝ) :
    ∑ i, f (σ i) = ∑ i, f i :=
  Equiv.sum_comp σ f

/-- A phase permutation preserves the average. -/
theorem phase_perm_average {n : ℕ} (hn : (n : ℝ) ≠ 0)
    (σ : Equiv.Perm (Fin n)) (f : Fin n → ℝ) :
    (∑ i, f (σ i)) / n = (∑ i, f i) / n := by
  rw [phase_perm_sum]

/-- D-pooling identity: pooled weighted sum splits over a
disjoint union of two phase blocks. -/
theorem pooling_split (s t : Finset ℕ) (h : Disjoint s t)
    (D f : ℕ → ℝ) :
    ∑ i ∈ s ∪ t, D i * f i =
      (∑ i ∈ s, D i * f i) + ∑ i ∈ t, D i * f i :=
  Finset.sum_union h

/-- If every phase value is at most M and D-weights are
nonnegative, the pooled sum is at most M times total weight. -/
theorem pooling_le (s : Finset ℕ) {D f : ℕ → ℝ} {M : ℝ}
    (hD : ∀ i ∈ s, 0 ≤ D i) (hf : ∀ i ∈ s, f i ≤ M) :
    ∑ i ∈ s, D i * f i ≤ M * ∑ i ∈ s, D i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have := mul_le_mul_of_nonneg_left (hf i hi) (hD i hi)
  linarith [this]

/-- Pooling lower bound, dual form. -/
theorem pooling_ge (s : Finset ℕ) {D f : ℕ → ℝ} {m : ℝ}
    (hD : ∀ i ∈ s, 0 ≤ D i) (hf : ∀ i ∈ s, m ≤ f i) :
    m * ∑ i ∈ s, D i ≤ ∑ i ∈ s, D i * f i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have := mul_le_mul_of_nonneg_left (hf i hi) (hD i hi)
  linarith [this]

/-- Constant phase value pools exactly. -/
theorem pooling_const (s : Finset ℕ) (D : ℕ → ℝ) (c : ℝ) :
    ∑ i ∈ s, D i * c = (∑ i ∈ s, D i) * c :=
  (Finset.sum_mul s D c).symm

/-- Average bound does not give a pointwise bound: explicit
countermodel shape -- average of (0, 2) is 1 while a phase
value exceeds 1.  This records the critic's obstruction. -/
theorem average_not_pointwise :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by
  norm_num

end CollatzConjecture.MuPhasePoolingCore
