import Mathlib

/-! Blocker packing lower-bound certificate (lean-fdbfec42002f).

Finite weak LP duality: a dual-feasible packing `y ≥ 0` with
`∑ i, A i j * y i ≤ c j` for every column `j` certifies the lower
bound `∑ i, b i * y i ≤ ∑ j, c j * x j` for every primal-feasible
`x ≥ 0` with `b i ≤ ∑ j, A i j * x j`.  Concrete ray29 packing
identification and any Q/Collatz conclusion remain unproved. -/

namespace BlockerPackingLB

open Finset

/-- Weak duality / packing lower bound, finite form. -/
theorem packing_lb {m n : Type*} (rows : Finset m) (cols : Finset n)
    (A : m → n → ℚ) (b : m → ℚ) (c : n → ℚ)
    (x : n → ℚ) (y : m → ℚ)
    (hx : ∀ j ∈ cols, 0 ≤ x j)
    (hy : ∀ i ∈ rows, 0 ≤ y i)
    (hprimal : ∀ i ∈ rows, b i ≤ ∑ j ∈ cols, A i j * x j)
    (hdual : ∀ j ∈ cols, ∑ i ∈ rows, A i j * y i ≤ c j) :
    ∑ i ∈ rows, b i * y i ≤ ∑ j ∈ cols, c j * x j := by
  calc ∑ i ∈ rows, b i * y i
      ≤ ∑ i ∈ rows, (∑ j ∈ cols, A i j * x j) * y i := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (hprimal i hi) (hy i hi)
    _ = ∑ i ∈ rows, ∑ j ∈ cols, A i j * x j * y i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul]
    _ = ∑ j ∈ cols, ∑ i ∈ rows, A i j * x j * y i :=
        Finset.sum_comm
    _ = ∑ j ∈ cols, (∑ i ∈ rows, A i j * y i) * x j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ ≤ ∑ j ∈ cols, c j * x j := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (hdual j hj) (hx j hj)

/-- Certificate form: any claimed bound `LB ≤ ∑ b i * y i` from a
    dual-feasible packing is a valid primal lower bound. -/
theorem lb_of_certificate {m n : Type*} (rows : Finset m) (cols : Finset n)
    (A : m → n → ℚ) (b : m → ℚ) (c : n → ℚ)
    (x : n → ℚ) (y : m → ℚ) {LB : ℚ}
    (hx : ∀ j ∈ cols, 0 ≤ x j)
    (hy : ∀ i ∈ rows, 0 ≤ y i)
    (hprimal : ∀ i ∈ rows, b i ≤ ∑ j ∈ cols, A i j * x j)
    (hdual : ∀ j ∈ cols, ∑ i ∈ rows, A i j * y i ≤ c j)
    (hLB : LB ≤ ∑ i ∈ rows, b i * y i) :
    LB ≤ ∑ j ∈ cols, c j * x j :=
  le_trans hLB (packing_lb rows cols A b c x y hx hy hprimal hdual)

/-- Scaling a dual-feasible packing by a nonnegative factor keeps
    dual feasibility (with scaled costs). -/
theorem dual_scaling {m n : Type*} (rows : Finset m) (cols : Finset n)
    (A : m → n → ℚ) (c : n → ℚ) (y : m → ℚ) {t : ℚ} (ht : 0 ≤ t)
    (hdual : ∀ j ∈ cols, ∑ i ∈ rows, A i j * y i ≤ c j) :
    ∀ j ∈ cols, ∑ i ∈ rows, A i j * (t * y i) ≤ t * c j := by
  intro j hj
  have h : ∑ i ∈ rows, A i j * (t * y i)
      = t * ∑ i ∈ rows, A i j * y i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  exact mul_le_mul_of_nonneg_left (hdual j hj) ht

/-- Exact sanity: one row, one column. -/
theorem sanity : (2 : ℚ) * 3 ≤ 7 * 1 := by norm_num

end BlockerPackingLB
