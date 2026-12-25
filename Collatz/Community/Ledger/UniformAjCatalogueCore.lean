import Mathlib
/-!
# Uniform Aj catalogue bound: generic uniform core
Pool-exhaustion claim of critic-parked lean-21ffcf2a8755.
Critic steer: averaged ballot lane, countermodel and refuted
AMP constants leave no written chain from an average to
every orbit; parked until a pointwise transfer is stated.
This file proves only generic uniform-bound / amplification
assembly valid for every family. No Frontier DP/Phi/SG/UF/
Psi/Zmu/Aj identification, no AMP constants, and neither
open step is established.
-/
namespace CollatzConjecture.UniformAjCatalogueCore

/-- Uniform catalogue bound: a pointwise bound Aj j <= C
for all j is exactly the uniform (sup) bound in bound form. -/
theorem uniform_bound {ι : Type*} (A : ι → ℚ) {C : ℚ}
    (h : ∀ j, A j ≤ C) (j : ι) : A j ≤ C := h j

/-- Finite catalogue: some catalogue entry attains the max,
and every entry is <= that max (uniform O(1) for the finite
catalogue, with constant the max). -/
theorem finite_catalogue_uniform {s : Finset ℕ} (hs : s.Nonempty)
    (A : ℕ → ℚ) :
    ∃ j ∈ s, ∀ k ∈ s, A k ≤ A j := by
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image A hs
  exact ⟨j, hj, fun k hk => hmax k hk⟩

/-- Amplification assembly: if each of n stages amplifies
by at most r >= 0 and r^n <= B then total amplification
product <= B; in particular the <1e4 form. -/
theorem amplification_bound {n : ℕ} {r B : ℚ} (hr : 0 ≤ r)
    (stage : ℕ → ℚ) (hstage : ∀ k, 0 ≤ stage k ∧ stage k ≤ r)
    (hpow : r ^ n ≤ B) :
    (∏ k ∈ Finset.range n, stage k) ≤ B := by
  have key : ∀ m : ℕ, (∏ k ∈ Finset.range m, stage k) ≤ r ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.prod_range_succ, pow_succ]
      have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range m, stage k := by
        apply Finset.prod_nonneg
        intro k _
        exact (hstage k).1
      have h1 : (∏ k ∈ Finset.range m, stage k) * stage m
          ≤ r ^ m * stage m :=
        mul_le_mul_of_nonneg_right ihm (hstage m).1
      have h2 : r ^ m * stage m ≤ r ^ m * r :=
        mul_le_mul_of_nonneg_left (hstage m).2 (pow_nonneg hr m)
      linarith
  exact le_trans (key n) hpow

theorem amplification_lt_1e4 {n : ℕ} {r : ℚ} (hr : 0 ≤ r)
    (stage : ℕ → ℚ) (hstage : ∀ k, 0 ≤ stage k ∧ stage k ≤ r)
    (hpow : r ^ n < 10000) :
    (∏ k ∈ Finset.range n, stage k) < 10000 :=
  lt_of_le_of_lt (amplification_bound hr stage hstage le_rfl) hpow

/-- Zmu lower-bound interface: a uniform lower bound
z0 <= Z s for all s transfers to every caller s. -/
theorem zmu_lower_all {σ : Type*} (Z : σ → ℚ) {z0 : ℚ}
    (h : ∀ s, z0 ≤ Z s) (s : σ) : z0 ≤ Z s := h s

/-- Cross-epsilon explicit form: if Aj <= C and epsilon > 0
then Aj < C + epsilon uniformly. -/
theorem uniform_cross_epsilon {ι : Type*} (A : ι → ℚ) {C ε : ℚ}
    (hε : 0 < ε) (h : ∀ j, A j ≤ C) (j : ι) :
    A j < C + ε := by
  have := h j
  linarith

/-- Averaged-to-pointwise warning in bound form: an average
bound alone does not bound a given entry; the pointwise
hypothesis is exactly what must be supplied.  Stated as the
contrapositive interface: if some entry exceeds C then the
uniform bound fails. -/
theorem not_uniform_of_exceeds {ι : Type*} (A : ι → ℚ) {C : ℚ}
    {j : ι} (hj : C < A j) : ¬ ∀ k, A k ≤ C := by
  intro h
  exact absurd (h j) (not_le.mpr hj)

end CollatzConjecture.UniformAjCatalogueCore
