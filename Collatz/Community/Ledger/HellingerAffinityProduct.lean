import Mathlib

/-! Hellinger affinity product bound (delegate
lean-aa2eb6aeccc9).

Finite core: the affinity `A(p,q) = ∑ √(p i * q i)` of two
probability weights is at most `1`, and total variation satisfies
`(∑ |p - q|)^2 ≤ 4 * (1 - A^2)`. For a product of per-coordinate
affinities `a j ∈ [0,1]`, the Weierstrass product inequality
`∏ a j ≥ 1 - ∑ (1 - a j)` turns a geometric Hellinger sum bound
`1 - a j ≤ C * r^j` (`0 ≤ r < 1`) into a uniform positive lower
bound on the total affinity, hence a uniform TV bound away
from `1`.

Identifying the concrete digit-Hellinger affinities, the
geometric sum input, and the E-cover consumer with `a`, `C`, `r`
here is an explicit unproved input. Nothing here proves E-cover
or Collatz. -/

namespace CollatzConjecture.HellingerAffinityProduct

open Finset

/-- Hellinger affinity of two finite weights. -/
noncomputable def affinity {ι : Type*} (S : Finset ι)
    (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ S, Real.sqrt (p i * q i)

/-- Affinity is nonnegative for nonnegative weights. -/
theorem affinity_nonneg {ι : Type*} (S : Finset ι) (p q : ι → ℝ) :
    0 ≤ affinity S p q :=
  Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)

/-- Affinity of probability weights is at most `1`
(Cauchy--Schwarz). -/
theorem affinity_le_one {ι : Type*} (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i)
    (hp1 : (∑ i ∈ S, p i) = 1) (hq1 : (∑ i ∈ S, q i) = 1) :
    affinity S p q ≤ 1 := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (q i))
  have hsqrt : ∀ i ∈ S, Real.sqrt (p i) * Real.sqrt (q i)
      = Real.sqrt (p i * q i) := by
    intro i hi
    rw [← Real.sqrt_mul (hp i hi)]
  rw [Finset.sum_congr rfl hsqrt] at hCS
  have h1 : (∑ i ∈ S, Real.sqrt (p i) ^ 2) = 1 := by
    rw [← hp1]
    exact Finset.sum_congr rfl
      (fun i hi => Real.sq_sqrt (hp i hi))
  have h2 : (∑ i ∈ S, Real.sqrt (q i) ^ 2) = 1 := by
    rw [← hq1]
    exact Finset.sum_congr rfl
      (fun i hi => Real.sq_sqrt (hq i hi))
  rw [h1, h2, mul_one] at hCS
  unfold affinity
  nlinarith [affinity_nonneg S p q, hCS,
    sq_nonneg (affinity S p q - 1)]

/-- Total variation bound: `(∑ |p - q|)^2 ≤ 4 * (1 - A^2)`. -/
theorem tv_sq_le {ι : Type*} (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i)
    (hp1 : (∑ i ∈ S, p i) = 1) (hq1 : (∑ i ∈ S, q i) = 1) :
    (∑ i ∈ S, |p i - q i|) ^ 2
      ≤ 4 * (1 - (affinity S p q) ^ 2) := by
  have hfact : ∀ i ∈ S, |p i - q i|
      = |Real.sqrt (p i) - Real.sqrt (q i)|
        * (Real.sqrt (p i) + Real.sqrt (q i)) := by
    intro i hi
    have h1 : p i - q i
        = (Real.sqrt (p i) - Real.sqrt (q i))
          * (Real.sqrt (p i) + Real.sqrt (q i)) := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (hp i hi),
        Real.sq_sqrt (hq i hi)]
    rw [h1, abs_mul,
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i => |Real.sqrt (p i) - Real.sqrt (q i)|)
    (fun i => Real.sqrt (p i) + Real.sqrt (q i))
  rw [Finset.sum_congr rfl hfact]
  have hA : affinity S p q
      = ∑ i ∈ S, Real.sqrt (p i) * Real.sqrt (q i) := by
    unfold affinity
    exact Finset.sum_congr rfl (fun i hi => by
      rw [← Real.sqrt_mul (hp i hi)])
  have hminus : (∑ i ∈ S,
        |Real.sqrt (p i) - Real.sqrt (q i)| ^ 2)
      = 2 - 2 * affinity S p q := by
    calc (∑ i ∈ S, |Real.sqrt (p i) - Real.sqrt (q i)| ^ 2)
        = ∑ i ∈ S, (p i + q i
            - 2 * (Real.sqrt (p i) * Real.sqrt (q i))) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [sq_abs, sub_sq, Real.sq_sqrt (hp i hi),
            Real.sq_sqrt (hq i hi)]
          ring
      _ = ((∑ i ∈ S, p i) + ∑ i ∈ S, q i)
            - 2 * ∑ i ∈ S, Real.sqrt (p i) * Real.sqrt (q i) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
            Finset.mul_sum]
      _ = 2 - 2 * affinity S p q := by
          rw [hp1, hq1, ← hA]; ring
  have hplus : (∑ i ∈ S,
        (Real.sqrt (p i) + Real.sqrt (q i)) ^ 2)
      = 2 + 2 * affinity S p q := by
    calc (∑ i ∈ S, (Real.sqrt (p i) + Real.sqrt (q i)) ^ 2)
        = ∑ i ∈ S, (p i + q i
            + 2 * (Real.sqrt (p i) * Real.sqrt (q i))) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [add_sq, Real.sq_sqrt (hp i hi),
            Real.sq_sqrt (hq i hi)]
          ring
      _ = ((∑ i ∈ S, p i) + ∑ i ∈ S, q i)
            + 2 * ∑ i ∈ S, Real.sqrt (p i) * Real.sqrt (q i) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.mul_sum]
      _ = 2 + 2 * affinity S p q := by
          rw [hp1, hq1, ← hA]; ring
  rw [hminus, hplus] at hCS
  nlinarith [hCS]

/-- Weierstrass product inequality: for `a j ∈ [0,1]`,
`1 - ∑ (1 - a j) ≤ ∏ a j`. -/
theorem one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a : ι → ℝ) (ha0 : ∀ j ∈ S, 0 ≤ a j)
    (ha1 : ∀ j ∈ S, a j ≤ 1) :
    1 - (∑ j ∈ S, (1 - a j)) ≤ ∏ j ∈ S, a j := by
  induction S using Finset.induction with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have ih' := ih (fun k hk => ha0 k (Finset.mem_insert_of_mem hk))
      (fun k hk => ha1 k (Finset.mem_insert_of_mem hk))
    have haj0 : 0 ≤ a j := ha0 j (Finset.mem_insert_self j S)
    have haj1 : a j ≤ 1 := ha1 j (Finset.mem_insert_self j S)
    have hprod0 : 0 ≤ ∏ k ∈ S, a k :=
      Finset.prod_nonneg
        (fun k hk => ha0 k (Finset.mem_insert_of_mem hk))
    have hprod1 : (∏ k ∈ S, a k) ≤ 1 := by
      have key : ∀ T : Finset ι, (∀ k ∈ T, 0 ≤ a k)
          → (∀ k ∈ T, a k ≤ 1) → (∏ k ∈ T, a k) ≤ 1 := by
        intro T
        induction T using Finset.induction with
        | empty => intro _ _; simp
        | insert j T hj ih =>
          intro h0 h1
          rw [Finset.prod_insert hj]
          have ih' := ih (fun k hk => h0 k (Finset.mem_insert_of_mem hk))
            (fun k hk => h1 k (Finset.mem_insert_of_mem hk))
          have haj0 : 0 ≤ a j := h0 j (Finset.mem_insert_self j T)
          have haj1 : a j ≤ 1 := h1 j (Finset.mem_insert_self j T)
          have hT0 : 0 ≤ ∏ k ∈ T, a k :=
            Finset.prod_nonneg
              (fun k hk => h0 k (Finset.mem_insert_of_mem hk))
          nlinarith [ih', haj0, haj1, hT0,
            mul_nonneg (sub_nonneg.mpr haj1) hT0]
      exact key S
        (fun k hk => ha0 k (Finset.mem_insert_of_mem hk))
        (fun k hk => ha1 k (Finset.mem_insert_of_mem hk))
    nlinarith [ih', haj0, haj1, hprod0, hprod1,
      mul_nonneg (sub_nonneg.mpr haj1) (sub_nonneg.mpr hprod1)]

/-- Geometric Hellinger sum bound: if `1 - a j ≤ C * r ^ j`
for `j < n`, `C ≥ 0`, `0 ≤ r < 1`, then the total affinity
product over `n` coordinates is at least `1 - C / (1 - r)`. -/
theorem prod_ge_of_geometric (n : ℕ) (a : ℕ → ℝ)
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hgeo : ∀ j, 1 - a j ≤ C * r ^ j) :
    1 - C / (1 - r) ≤ ∏ j ∈ Finset.range n, a j := by
  have hsum : (∑ j ∈ Finset.range n, (1 - a j))
      ≤ C / (1 - r) := by
    calc (∑ j ∈ Finset.range n, (1 - a j))
        ≤ ∑ j ∈ Finset.range n, C * r ^ j :=
          Finset.sum_le_sum (fun j _ => hgeo j)
      _ = C * ∑ j ∈ Finset.range n, r ^ j := by
          rw [Finset.mul_sum]
      _ ≤ C * (1 / (1 - r)) := by
          apply mul_le_mul_of_nonneg_left _ hC
          have hgeom : (∑ j ∈ Finset.range n, r ^ j)
              = (1 - r ^ n) / (1 - r) := by
            rw [geom_sum_eq (ne_of_lt hr1),
              div_eq_div_iff (by linarith) (by linarith)]
            ring
          rw [hgeom]
          rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 - r),
            one_div_mul_cancel (by linarith : (1:ℝ) - r ≠ 0)]
          nlinarith [pow_nonneg hr0 n]
      _ = C / (1 - r) := by ring
  have hprod := one_sub_sum_le_prod (Finset.range n) a
    (fun j _ => ha0 j) (fun j _ => ha1 j)
  linarith

end CollatzConjecture.HellingerAffinityProduct
