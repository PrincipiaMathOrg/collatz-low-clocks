import Mathlib
import Collatz.Community.Ledger.KernelTelescoping

/-!
Reference-optimality floors (lean-a64f4037b31d, source
thinking-g n-723cda7157).  For any reference matrix `R`, the
pooled-plus-heterogeneity shapes `Bmu` and `Bsup` bound the
law and sup totals respectively, so no reference choice beats
those floors.

Hypothesis note: in the source `mu` is a base law.  The law
bound is false for an arbitrary row vector (mu = 2 e1,
B = R = I, f = e1 gives 2 <= 1), so the explicit hypothesis
`sum i, |mu i| <= 1` is included; a probability law satisfies
it.  No stochasticity is assumed for `B` or `R`.
-/

namespace ReferenceOptimalityFloors

open Finset Matrix

/-- Sup norm of a finite real vector, as an `iSup`. -/
noncomputable def supAbs {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ⨆ i, |x i|

theorem abs_le_supAbs {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ supAbs x := by
  unfold supAbs
  exact le_ciSup (Set.Finite.bddAbove (Set.finite_range (fun j : Fin n => |x j|))) i

theorem supAbs_le {n : ℕ} [Nonempty (Fin n)] {x : Fin n → ℝ}
    {a : ℝ} (h : ∀ i, |x i| ≤ a) : supAbs x ≤ a := by
  unfold supAbs
  exact ciSup_le h

theorem supAbs_nonneg {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) : 0 ≤ supAbs x :=
  le_trans (abs_nonneg _) (abs_le_supAbs x (Classical.arbitrary _))

/-- A row vector of `l1` norm at most `1` (in particular a
probability law) pairs against a vector at most its sup norm. -/
theorem abs_dot_le_supAbs {n : ℕ} [Nonempty (Fin n)]
    {mu x : Fin n → ℝ} (hmu : ∑ i, |mu i| ≤ 1) :
    |mu ⬝ᵥ x| ≤ supAbs x := by
  have hS : 0 ≤ supAbs x := supAbs_nonneg x
  calc |mu ⬝ᵥ x| = |∑ i, mu i * x i| := by
          rfl
    _ ≤ ∑ i, |mu i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |mu i| * |x i| := by
          apply Finset.sum_congr rfl
          intro i _
          rw [abs_mul]
    _ ≤ ∑ i, |mu i| * supAbs x := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left
            (abs_le_supAbs x i) (abs_nonneg _)
    _ = (∑ i, |mu i|) * supAbs x := by
          rw [Finset.sum_mul]
    _ ≤ 1 * supAbs x :=
          mul_le_mul_of_nonneg_right hmu hS
    _ = supAbs x := one_mul _

/-- Law shape: pooled sup term plus directional heterogeneity. -/
noncomputable def Bmu {n : ℕ} (mu : Fin n → ℝ)
    (B R : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (m : ℕ) : ℝ :=
  supAbs ((R ^ m) *ᵥ f)
    + ∑ k ∈ range m,
        |mu ⬝ᵥ ((B ^ (m - 1 - k) * (B - R) * R ^ k) *ᵥ f)|

/-- Sup shape: pooled sup term plus sup heterogeneity. -/
noncomputable def Bsup {n : ℕ}
    (B R : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (m : ℕ) : ℝ :=
  supAbs ((R ^ m) *ᵥ f)
    + ∑ k ∈ range m,
        supAbs ((B ^ (m - 1 - k) * (B - R) * R ^ k) *ᵥ f)

/-- Telescoping, restated from the landed KernelTelescoping. -/
theorem telescoping {n : ℕ}
    (B R : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    B ^ m - R ^ m
      = ∑ k ∈ range m, B ^ (m - 1 - k) * (B - R) * R ^ k :=
  KernelTelescoping.pow_sub_pow_eq_sum R B m

/-- Law floor: for any reference `R` and any law-like `mu`,
`|mu B^m f| <= Bmu`. -/
theorem abs_mu_pow_le_Bmu {n : ℕ} [Nonempty (Fin n)]
    {mu : Fin n → ℝ} (hmu : ∑ i, |mu i| ≤ 1)
    (B R : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (m : ℕ) :
    |mu ⬝ᵥ ((B ^ m) *ᵥ f)| ≤ Bmu mu B R f m := by
  have h := KernelTelescoping.abs_mu_pow_le mu f R B m
  have hpool : |mu ⬝ᵥ ((R ^ m) *ᵥ f)| ≤ supAbs ((R ^ m) *ᵥ f) :=
    abs_dot_le_supAbs hmu
  unfold Bmu
  linarith [h, hpool]

/-- Vector form of telescoping applied to `f`. -/
theorem pow_mulVec_eq {n : ℕ}
    (B R : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (m : ℕ) :
    (B ^ m) *ᵥ f = (R ^ m) *ᵥ f
      + ∑ k ∈ range m, (B ^ (m - 1 - k) * (B - R) * R ^ k) *ᵥ f := by
  have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M *ᵥ f)
    (telescoping B R m)
  simp only [Matrix.sub_mulVec, Matrix.sum_mulVec] at h2
  rw [sub_eq_iff_eq_add.mp h2, add_comm]

/-- Sup floor: for any reference `R`,
`supAbs (B^m f) <= Bsup`. -/
theorem supAbs_pow_le_Bsup {n : ℕ} [Nonempty (Fin n)]
    (B R : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (m : ℕ) :
    supAbs ((B ^ m) *ᵥ f) ≤ Bsup B R f m := by
  apply supAbs_le
  intro i
  have hi := congrFun (pow_mulVec_eq B R f m) i
  simp only [Pi.add_apply, Finset.sum_apply] at hi
  rw [hi]
  unfold Bsup
  refine le_trans (abs_add_le _ _) ?_
  apply add_le_add (abs_le_supAbs _ i)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro k _
  exact abs_le_supAbs _ i

/-- Equality in the sup shape at the own-kernel reference
`R = B`: the heterogeneity sum vanishes. -/
theorem supAbs_zero {n : ℕ} [Nonempty (Fin n)] :
    supAbs (0 : Fin n → ℝ) = 0 :=
  le_antisymm (supAbs_le (by simp)) (supAbs_nonneg _)

theorem Bsup_self {n : ℕ} [Nonempty (Fin n)]
    (B : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (m : ℕ) :
    Bsup B B f m = supAbs ((B ^ m) *ᵥ f) := by
  unfold Bsup
  simp [supAbs_zero]

#print axioms abs_mu_pow_le_Bmu
#print axioms supAbs_pow_le_Bsup
#print axioms Bsup_self

end ReferenceOptimalityFloors
