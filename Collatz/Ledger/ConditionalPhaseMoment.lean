import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Stability of the squared conditional phase means -/

namespace CollatzConjecture

open Finset

/-- The contribution of a row of mass `a` and first moment `b`. -/
noncomputable def conditionalRowSquareMass (a b : ℝ) : ℝ := a * (b / a)^2

private theorem rowMass_mul_mean {a b L : ℝ} (hb : |b| ≤ L*a) :
    a * (b/a) = b := by
  by_cases hz : a = 0
  · have hb0 : b = 0 := by
      rw [hz, mul_zero] at hb
      exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
    simp [hz,hb0]
  · exact mul_comm a _ |>.trans (div_mul_cancel₀ b hz)

private theorem abs_rowMean_le {a b L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hb : |b| ≤ L*a) : |b/a| ≤ L := by
  rcases ha.eq_or_lt with hz | hpos
  · simp [← hz, hL]
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact hb

/-- Any proposed score on one row gives a lower bound for its contribution. -/
theorem conditionalRowQuadratic_le {a b L : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ L*a) (z : ℝ) :
    2*b*z-a*z^2 ≤ conditionalRowSquareMass a b := by
  have hm := congrArg (fun v : ℝ => v*z) (rowMass_mul_mean hb)
  have hr := mul_nonneg ha (sq_nonneg (z-b/a))
  unfold conditionalRowSquareMass
  nlinarith only [hm, hr]

private theorem conditionalRowQuadratic_at_mean {a b L : ℝ} (hb : |b| ≤ L*a) :
    2*b*(b/a)-a*(b/a)^2 = conditionalRowSquareMass a b := by
  have hm := congrArg (fun v : ℝ => v*(b/a)) (rowMass_mul_mean hb)
  unfold conditionalRowSquareMass
  nlinarith only [hm]

private theorem conditionalRowSquareMass_sub_le {a b a' b' L : ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hb : |b| ≤ L*a) (hb' : |b'| ≤ L*a') :
    conditionalRowSquareMass a b - conditionalRowSquareMass a' b' ≤
      2*L*|b-b'| + L^2*|a-a'| := by
  let z := b/a
  have hz : |z| ≤ L := abs_rowMean_le ha hL hb
  have hz2 : z^2 ≤ L^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hz) (add_nonneg hL (abs_nonneg z))
    nlinarith only [hh, sq_abs z]
  have hprod : (b-b')*z ≤ |b-b'| * L := calc
    _ ≤ |(b-b')*z| := le_abs_self _
    _ = |b-b'| * |z| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have hmass : -(a-a')*z^2 ≤ |a-a'| * L^2 :=
    mul_le_mul (neg_le_abs _) hz2 (sq_nonneg _) (abs_nonneg _)
  have hown : 2*b*z-a*z^2 = conditionalRowSquareMass a b :=
    conditionalRowQuadratic_at_mean hb
  have hother := conditionalRowQuadratic_le ha' hb' z
  nlinarith only [hown, hother, hprod, hmass]

/-- Changes in row masses and moments control the error without any lower
bound on the mass of an individual row. -/
theorem abs_conditionalRowSquareMass_sub_le {a b a' b' L : ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hb : |b| ≤ L*a) (hb' : |b'| ≤ L*a') :
    |conditionalRowSquareMass a b - conditionalRowSquareMass a' b'| ≤
      2*L*|b-b'| + L^2*|a-a'| := by
  apply abs_le.mpr
  constructor
  · have h := conditionalRowSquareMass_sub_le hL ha' ha hb' hb
    rw [abs_sub_comm b' b, abs_sub_comm a' a] at h
    linarith only [h]
  · exact conditionalRowSquareMass_sub_le hL ha ha' hb hb'

/-- Sum the error bound over all rows, including rows that are empty in
either sample. -/
theorem sum_abs_conditionalRowSquareMass_sub_le {ι : Type*} (S : Finset ι)
    (a b a' b' : ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (ha : ∀ i ∈ S, 0 ≤ a i) (ha' : ∀ i ∈ S, 0 ≤ a' i)
    (hb : ∀ i ∈ S, |b i| ≤ L*a i) (hb' : ∀ i ∈ S, |b' i| ≤ L*a' i) :
    ∑ i ∈ S, |conditionalRowSquareMass (a i) (b i) - conditionalRowSquareMass (a' i) (b' i)| ≤
      ∑ i ∈ S, (2*L*|b i-b' i| + L^2*|a i-a' i|) := by
  exact sum_le_sum fun i hi => abs_conditionalRowSquareMass_sub_le hL
    (ha i hi) (ha' i hi) (hb i hi) (hb' i hi)

#print axioms conditionalRowQuadratic_le
#print axioms abs_conditionalRowSquareMass_sub_le
#print axioms sum_abs_conditionalRowSquareMass_sub_le

end CollatzConjecture
