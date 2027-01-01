import Mathlib

/-! Phase-guard TV bounds companion (lean-d; parent
lean-8feaee8d2c05 PhaseGuardAlgebra landed 76cd643d). Abstract only: overlap lower bound
implies a TV upper bound, and a chi-square bound implies a TV
bound for a reweighted row p i = q i * L i. Persistence, uniform
gamma and StepOnS are NOT established; no concrete kernel. -/

namespace PhaseGuardTVBound

open Finset

theorem min_eq_half' {a b : ℝ} : min a b = (a + b - |a - b|) / 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

/-- Overlap at least delta forces TV at most 1 - delta. -/
theorem tv_le_one_sub_of_overlap {n : ℕ} {p q : Fin n → ℝ} {δ : ℝ}
    (hpsum : ∑ y, p y = 1) (hqsum : ∑ y, q y = 1)
    (hover : δ ≤ ∑ y, min (p y) (q y)) :
    (1 / 2 : ℝ) * ∑ y, |p y - q y| ≤ 1 - δ := by
  have hterm : ∀ y : Fin n,
      min (p y) (q y) = (p y + q y) / 2 - |p y - q y| / 2 := by
    intro y; rw [min_eq_half']; ring
  have hident : ∑ y, min (p y) (q y)
      = 1 - (1 / 2 : ℝ) * ∑ y, |p y - q y| := by
    rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_sub_distrib]
    have h1 : ∑ y : Fin n, (p y + q y) / 2 = 1 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hpsum, hqsum]; norm_num
    have h2 : ∑ y : Fin n, |p y - q y| / 2
        = (1 / 2 : ℝ) * ∑ y, |p y - q y| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    rw [h1, h2]
  linarith

/-- TV between probability rows lies in [0, 1]. -/
theorem tv_mem_Icc {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hpsum : ∑ y, p y = 1) (hqsum : ∑ y, q y = 1) :
    0 ≤ (1 / 2 : ℝ) * ∑ y, |p y - q y|
      ∧ (1 / 2 : ℝ) * ∑ y, |p y - q y| ≤ 1 := by
  constructor
  · exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg (fun y _ => abs_nonneg _))
  · have hover : (0 : ℝ) ≤ ∑ y, min (p y) (q y) :=
      Finset.sum_nonneg (fun y _ => le_min (hp y) (hq y))
    have h := tv_le_one_sub_of_overlap hpsum hqsum hover
    linarith

/-- Chi-square controls TV for a reweighted row: if p i = q i * L i
then TV(p,q)^2 <= (1/4) * sum q (L-1)^2. -/
theorem tv_sq_le_chi2_div_four {n : ℕ} {q L : Fin n → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1) :
    ((1 / 2 : ℝ) * ∑ i, |q i * L i - q i|) ^ 2
      ≤ (∑ i, q i * (L i - 1) ^ 2) / 4 := by
  have hterm : ∀ i : Fin n, |q i * L i - q i| = q i * |L i - 1| := by
    intro i
    have h : q i * L i - q i = q i * (L i - 1) := by ring
    rw [h, abs_mul, abs_of_nonneg (hq i)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (q i)) (fun i => Real.sqrt (q i) * |L i - 1|)
  have hprod : ∀ i : Fin n,
      Real.sqrt (q i) * (Real.sqrt (q i) * |L i - 1|) = q i * |L i - 1| := by
    intro i; rw [← mul_assoc, Real.mul_self_sqrt (hq i)]
  have hsq1 : ∀ i : Fin n, Real.sqrt (q i) ^ 2 = q i :=
    fun i => Real.sq_sqrt (hq i)
  have hsq2 : ∀ i : Fin n,
      (Real.sqrt (q i) * |L i - 1|) ^ 2 = q i * (L i - 1) ^ 2 := by
    intro i; rw [mul_pow, Real.sq_sqrt (hq i), sq_abs]
  rw [Finset.sum_congr rfl (fun i _ => hprod i),
    Finset.sum_congr rfl (fun i _ => hsq1 i),
    Finset.sum_congr rfl (fun i _ => hsq2 i), hqsum, one_mul] at hcs
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  nlinarith [hcs]

end PhaseGuardTVBound
