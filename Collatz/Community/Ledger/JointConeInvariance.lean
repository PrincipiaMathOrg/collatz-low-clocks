import Mathlib

/-!
# Joint cone invariance certificate (conditional formalization)

Abstract LP-dual certificate interface for the joint-cone route of
n-eef0e7590b / n-5cbb7890d3: a cone cut out by finitely many linear
constraints `Hx ≤ u` (componentwise) is invariant under a linear
dynamics `M` whenever there is a certificate matrix `Y` with
`HM = YH`, `Y ≥ 0` entrywise, and `Yu ≤ u`; every dual objective
`c = Hᵀy` with `y ≥ 0` is then bounded by `yᵀu` on the cone, and
the bound persists along the whole `M`-orbit.

Matrices are plain functions of two variables and matrix-vector
application is the explicit sum `mv`, so the file needs no matrix
notation. No concrete constraint matrix, dynamics, bound vector, or
certificate is constructed here, and no J5/J3 bound is proved:
n-5cbb7890d3 shows the natural finite LP cone family (target box +
propagation + pair/S + mean-zero + one-step image) has optima
strictly above the J targets, so existence of a certificate proving
the revised J bounds remains open. Neither row-314 callback is
discharged.
-/

namespace JointConeInvariance

/-- Matrix-vector application as an explicit sum: `(mv A x) i` is
`∑ j, A i j * x j`. -/
def mv {a b : Type*} [Fintype b] (A : a → b → ℝ) (x : b → ℝ) : a → ℝ :=
  fun i => ∑ j, A i j * x j

/-- The cone cut out by `Hx ≤ u` (componentwise). -/
def InCone {m n : Type*} [Fintype n] (H : m → n → ℝ) (u : m → ℝ)
    (x : n → ℝ) : Prop :=
  ∀ i, mv H x i ≤ u i

/-- Entrywise-nonnegative certificate matrices preserve
componentwise order under `mv`. -/
theorem mv_le_of_nonneg {m n : Type*} [Fintype n]
    {Y : m → n → ℝ} {v u : n → ℝ}
    (hY : ∀ i j, 0 ≤ Y i j) (hv : ∀ j, v j ≤ u j) (i : m) :
    mv Y v i ≤ mv Y u i := by
  simp only [mv]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (hv j) (hY i j)

/-- Composition of explicit matrix-vector applications:
`mv H (mv M x) = mv Y (mv H x)` rearranged entrywise. -/
theorem mv_comp_eq {m n : Type*} [Fintype m] [Fintype n]
    {H : m → n → ℝ} {M : n → n → ℝ} {Y : m → m → ℝ} {x : n → ℝ}
    (hHM : ∀ i k, (∑ j, H i j * M j k) = ∑ j, Y i j * H j k) (i : m) :
    mv H (mv M x) i = mv Y (mv H x) i := by
  have hL : mv H (mv M x) i
      = ∑ k, (∑ j, H i j * M j k) * x k := by
    simp only [mv, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hR : mv Y (mv H x) i
      = ∑ k, (∑ j, Y i j * H j k) * x k := by
    simp only [mv, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hL, hR]
  apply Finset.sum_congr rfl
  intro k _
  rw [hHM i k]

/-- Certificate implies invariance: `HM = YH` entrywise, `Y ≥ 0`,
and `Yu ≤ u` send the cone `{x | Hx ≤ u}` into itself under `M`. -/
theorem cone_invariant {m n : Type*} [Fintype m] [Fintype n]
    {H : m → n → ℝ} {M : n → n → ℝ} {Y : m → m → ℝ} {u : m → ℝ}
    (hHM : ∀ i k, (∑ j, H i j * M j k) = ∑ j, Y i j * H j k)
    (hY : ∀ i j, 0 ≤ Y i j)
    (hYu : ∀ i, mv Y u i ≤ u i) {x : n → ℝ}
    (hx : InCone H u x) :
    InCone H u (mv M x) := by
  intro i
  calc mv H (mv M x) i = mv Y (mv H x) i := mv_comp_eq hHM i
    _ ≤ mv Y u i := mv_le_of_nonneg hY hx i
    _ ≤ u i := hYu i

/-- The cone is invariant under every iterate of the dynamics
(iteration of the linear map `x ↦ mv M x`). -/
theorem cone_iterate_invariant {m n : Type*} [Fintype m] [Fintype n]
    {H : m → n → ℝ} {M : n → n → ℝ} {Y : m → m → ℝ} {u : m → ℝ}
    (hHM : ∀ i k, (∑ j, H i j * M j k) = ∑ j, Y i j * H j k)
    (hY : ∀ i j, 0 ≤ Y i j)
    (hYu : ∀ i, mv Y u i ≤ u i) {x : n → ℝ}
    (hx : InCone H u x) (k : ℕ) :
    InCone H u (((fun x => mv M x)^[k]) x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact cone_invariant hHM hY hYu ih

/-- Dual objective bound on the cone: if `y ≥ 0` then the functional
`x ↦ ∑ i, y i * (Hx) i` is at most `∑ i, y i * u i` whenever
`Hx ≤ u` componentwise. -/
theorem dual_objective_le {m n : Type*} [Fintype m] [Fintype n]
    {H : m → n → ℝ} {u : m → ℝ} {y : m → ℝ} {x : n → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hx : InCone H u x) :
    (∑ i, y i * mv H x i) ≤ ∑ i, y i * u i := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hx i) (hy i)

/-- Objective bound for the dual objective `c k = ∑ i, H i k * y i`
with `y ≥ 0`: `∑ k, c k * x k ≤ ∑ i, y i * u i` on the cone, at
every iterate of a certified invariant dynamics. -/
theorem objective_le_of_dual {m n : Type*} [Fintype m] [Fintype n]
    {H : m → n → ℝ} {M : n → n → ℝ} {Y : m → m → ℝ} {u : m → ℝ}
    (hHM : ∀ i k, (∑ j, H i j * M j k) = ∑ j, Y i j * H j k)
    (hY : ∀ i j, 0 ≤ Y i j)
    (hYu : ∀ i, mv Y u i ≤ u i)
    {y : m → ℝ} {c : n → ℝ} (hc : ∀ k, c k = ∑ i, H i k * y i)
    (hy : ∀ i, 0 ≤ y i) {x : n → ℝ} (hx : InCone H u x) (k : ℕ) :
    (∑ j, c j * (((fun x => mv M x)^[k]) x) j) ≤ ∑ i, y i * u i := by
  have hEq : (∑ j, c j * (((fun x => mv M x)^[k]) x) j)
      = ∑ i, y i * mv H (((fun x => mv M x)^[k]) x) i := by
    simp only [hc, mv, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hEq]
  exact dual_objective_le hy (cone_iterate_invariant hHM hY hYu hx k)

end JointConeInvariance
