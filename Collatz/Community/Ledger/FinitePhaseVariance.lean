import Mathlib

namespace CollatzConjecture.FinitePhaseVariance

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

noncomputable def mean (w v : ι → ℝ) : ℝ := ∑ i, w i * v i

noncomputable def variance (w v : ι → ℝ) : ℝ :=
  (∑ i, w i * (v i)^2) - (mean w v)^2

theorem pairwise_identity (w v : ι → ℝ) (hw : ∑ i, w i = 1) :
    variance w v = (1/2 : ℝ) * ∑ i, ∑ j, w i * w j * (v i-v j)^2 := by
  classical
  have hi (i : ι) :
      (∑ j, w i * w j * (v i-v j)^2) =
      w i * (v i)^2 * (∑ j, w j) -
      (2 * w i * v i) * (∑ j, w j * v j) +
      w i * (∑ j, w j * (v j)^2) := by
    calc
      _ = ∑ j, (w i*(v i)^2*w j -
          (2*w i*v i)*(w j*v j) + w i*(w j*(v j)^2)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hall :
      (∑ i, ∑ j, w i * w j * (v i-v j)^2) =
      2 * ((∑ i, w i*(v i)^2) - (∑ i, w i*v i)^2) := by
    simp_rw [hi, hw, mul_one]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, hw]
    have hmiddle : (∑ i, 2*w i*v i) = 2*(∑ i, w i*v i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hmiddle]
    ring
  rw [hall]
  unfold variance mean
  ring

theorem variance_nonneg (w v : ι → ℝ) (hw : ∑ i, w i = 1)
    (hw0 : ∀ i, 0 ≤ w i) : 0 ≤ variance w v := by
  rw [pairwise_identity w v hw]
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw0 i) (hw0 j)) (sq_nonneg (v i-v j))

theorem symmetric_row_bound [DecidableEq ι] (a : ι → ι → ℝ) (i0 : ι)
    (ha : ∀ i j, 0 ≤ a i j) (hsym : ∀ i j, a i j = a j i)
    (hdiag : a i0 i0 = 0) :
    2*(∑ j, a i0 j) ≤ ∑ i, ∑ j, a i j := by
  have hsplit := Finset.sum_erase_add Finset.univ
    (fun i => ∑ j, a i j) (Finset.mem_univ i0)
  have hcol : (∑ i ∈ Finset.univ.erase i0, a i i0) ≤
      ∑ i ∈ Finset.univ.erase i0, ∑ j, a i j := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (fun j _ => ha i j) (Finset.mem_univ i0)
  have hrow : (∑ i ∈ Finset.univ.erase i0, a i i0) = ∑ j, a i0 j := by
    simp_rw [hsym _ i0]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i0), hdiag, sub_zero]
  rw [hrow] at hcol
  linarith

noncomputable def squaredSeparation (v z : ι → ℝ) (i j : ι) : ℝ :=
  (v i-v j)^2+(z i-z j)^2

theorem two_test_lower_bound (w v z : ι → ℝ) (hw : ∑ i, w i = 1)
    (hw0 : ∀ i, 0 ≤ w i) (i0 : ι) (δ : ℝ)
    (hgap : ∀ j, j ≠ i0 → δ^2 ≤ squaredSeparation v z i0 j) :
    δ^2*w i0*(1-w i0) ≤ variance w v + variance w z := by
  classical
  let D := squaredSeparation v z
  have hD0 (i : ι) : D i i = 0 := by simp [D, squaredSeparation]
  have hDn (i j : ι) : 0 ≤ D i j := by dsimp [D, squaredSeparation]; positivity
  have hsumw : (∑ j ∈ Finset.univ.erase i0, w j) = 1-w i0 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i0), hw]
  have hrow : δ^2*(1-w i0) ≤ ∑ j, w j*D i0 j := by
    calc
      _ = ∑ j ∈ Finset.univ.erase i0, w j*δ^2 := by
        rw [← Finset.sum_mul, hsumw]
        ring
      _ ≤ ∑ j ∈ Finset.univ.erase i0, w j*D i0 j := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hgap j (Finset.ne_of_mem_erase hj)) (hw0 j)
      _ = _ := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i0), hD0]
        simp
  have hrow' := mul_le_mul_of_nonneg_left hrow (hw0 i0)
  let a := fun i j => w i*w j*D i j
  have hs := symmetric_row_bound a i0
    (fun i j => by dsimp [a]; exact mul_nonneg (mul_nonneg (hw0 i) (hw0 j)) (hDn i j))
    (fun i j => by dsimp [a, D, squaredSeparation]; ring)
    (by simp [a, hD0])
  have harow : (∑ j, a i0 j) = w i0*(∑ j, w j*D i0 j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [a]
    ring
  have hatotal : (∑ i, ∑ j, a i j) =
      2*(variance w v+variance w z) := by
    rw [pairwise_identity w v hw, pairwise_identity w z hw]
    simp_rw [a, D, squaredSeparation, mul_add, Finset.sum_add_distrib]
    ring
  rw [harow, hatotal] at hs
  nlinarith

theorem two_test_of_zero_coordinate (w v z : ι → ℝ)
    (hw : ∑ i, w i = 1) (hw0 : ∀ i, 0 ≤ w i) (i0 : ι)
    (δ : ℝ) (hδ : 0 ≤ δ) (hv : δ ≤ v i0) (hz : δ ≤ z i0)
    (hzero : ∀ j, j ≠ i0 → v j = 0 ∨ z j = 0) :
    δ^2*w i0*(1-w i0) ≤ variance w v+variance w z := by
  apply two_test_lower_bound w v z hw hw0 i0 δ
  intro j hj
  dsimp [squaredSeparation]
  rcases hzero j hj with h | h
  · rw [h]
    nlinarith [sq_nonneg (z i0-z j)]
  · rw [h]
    nlinarith [sq_nonneg (v i0-v j)]

#print axioms pairwise_identity
#print axioms variance_nonneg
#print axioms two_test_lower_bound
#print axioms two_test_of_zero_coordinate

end CollatzConjecture.FinitePhaseVariance
