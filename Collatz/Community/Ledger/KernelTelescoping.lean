import Mathlib

/-!
Kernel-difference telescoping identity (lean-b9c210389a2d).
Consumer: thinking-g c84b consumer bound n-c3f7494875 /
n-db1d710fa9 (pooled-vs-heterogeneity decomposition).
-/

namespace KernelTelescoping

open Finset Matrix

/-- Ring telescoping: `B ^ m - A ^ m` as a sum of one-step
kernel differences. -/
theorem pow_sub_pow_eq_sum {R : Type*} [Ring R] (A B : R) :
    ∀ m : ℕ, B ^ m - A ^ m
      = ∑ k ∈ range m, B ^ (m - 1 - k) * (B - A) * A ^ k := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    have hterm : ∀ k ∈ range m,
        B ^ (m + 1 - 1 - (k + 1)) * (B - A) * A ^ (k + 1)
          = (B ^ (m - 1 - k) * (B - A) * A ^ k) * A := by
      intro k _
      have hexp : m + 1 - 1 - (k + 1) = m - 1 - k := by omega
      rw [hexp, pow_succ]
      noncomm_ring
    rw [sum_congr rfl hterm, ← sum_mul, ← ih]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one]
    rw [pow_succ, pow_succ]
    noncomm_ring

/-- Pairing form: any additive functional of the matrix
(for instance `M ↦ μ ⬝ᵥ M *ᵥ f`) telescopes. -/
theorem pairing_telescoping {n : ℕ}
    (φ : Matrix (Fin n) (Fin n) ℝ →+ ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    φ (B ^ m) - φ (A ^ m)
      = ∑ k ∈ range m, φ (B ^ (m - 1 - k) * (B - A) * A ^ k) := by
  rw [← map_sub, pow_sub_pow_eq_sum, map_sum]

/-- Concrete row-vector / vector pairing. -/
noncomputable def pairHom {n : ℕ} (μ f : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →+ ℝ where
  toFun M := μ ⬝ᵥ (M *ᵥ f)
  map_zero' := by simp
  map_add' M N := by simp [Matrix.add_mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Goal form: `μ B^m f - μ A^m f` telescoping sum. -/
theorem mu_pow_sub_mu_pow {n : ℕ} (μ f : Fin n → ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    μ ⬝ᵥ ((B ^ m) *ᵥ f) - μ ⬝ᵥ ((A ^ m) *ᵥ f)
      = ∑ k ∈ range m,
          μ ⬝ᵥ ((B ^ (m - 1 - k) * (B - A) * A ^ k) *ᵥ f) :=
  pairing_telescoping (pairHom μ f) A B m

/-- Absolute-value corollary (consumer bound form). -/
theorem abs_mu_pow_le {n : ℕ} (μ f : Fin n → ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    |μ ⬝ᵥ ((B ^ m) *ᵥ f)|
      ≤ |μ ⬝ᵥ ((A ^ m) *ᵥ f)|
        + ∑ k ∈ range m,
            |μ ⬝ᵥ ((B ^ (m - 1 - k) * (B - A) * A ^ k) *ᵥ f)| := by
  have h := mu_pow_sub_mu_pow μ f A B m
  have h1 : μ ⬝ᵥ ((B ^ m) *ᵥ f)
      = μ ⬝ᵥ ((A ^ m) *ᵥ f)
        + ∑ k ∈ range m,
            μ ⬝ᵥ ((B ^ (m - 1 - k) * (B - A) * A ^ k) *ᵥ f) := by
    linarith [h]
  rw [h1]
  exact (abs_add_le _ _).trans
    (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))

#print axioms pow_sub_pow_eq_sum
#print axioms mu_pow_sub_mu_pow
#print axioms abs_mu_pow_le

end KernelTelescoping
