import Mathlib

/- Eta non-identification from terminal marginals and S-control
estimand shift, finite forms (lean-d, lean-423d9a85753d; source
thinking-g n-5b1f7db72b).  (1) Four augmented states in two
classes {0,1} and {2,3}.  The class-flip kernel (i maps to i+2)
and the per-class-constant kernel (rows in a class are uniform
on the opposite class) have IDENTICAL per-class pooled terminal
laws, yet TV contraction of the paired laws delta_0, delta_1
(both in class {0,1}, initial TV 1) is 1 for the flip kernel and
0 for the per-class-constant kernel: per-class terminal
aggregates do not bound eta.  (2) A pooled ratio (G1+G2)/(S1+S2)
is the S-weighted, not unweighted, average of stratum ratios
G_i/S_i, and the two differ in an explicit example:
conditioning/reweighting on the denominator S changes the
estimand.  Consumer: M_g/gamma readout typing checker.
NOT claimed: any eta_g or gamma value, uniform gamma, StepOnS,
or Collatz. -/

namespace CollatzConjecture.EtaNonIdentification

/-- Pushforward of a law on Fin 4 through a kernel. -/
def push (mu : Fin 4 → ℚ) (K : Fin 4 → Fin 4 → ℚ) : Fin 4 → ℚ :=
  fun j => ∑ i, mu i * K i j

/-- Total variation distance on Fin 4. -/
def tv (p q : Fin 4 → ℚ) : ℚ :=
  (∑ j, |p j - q j|) / 2

/-- Point mass at a. -/
def delta (a : Fin 4) : Fin 4 → ℚ := fun i => if i = a then 1 else 0

/-- Class-flip kernel: i maps deterministically to i+2 (mod 4),
preserving the within-class coordinate. -/
def flipKernel : Fin 4 → Fin 4 → ℚ :=
  fun i j => if j = i + 2 then 1 else 0

/-- Per-class-constant kernel: rows in class {0,1} are uniform on
{2,3}; rows in class {2,3} are uniform on {0,1}. -/
def classConstKernel : Fin 4 → Fin 4 → ℚ :=
  fun i j =>
    if i = 0 ∨ i = 1 then
      (if j = 2 ∨ j = 3 then 1 / 2 else 0)
    else
      (if j = 0 ∨ j = 1 then 1 / 2 else 0)

/-- Equal-weight pooled terminal law for class {0,1}. -/
def pooled0 (K : Fin 4 → Fin 4 → ℚ) : Fin 4 → ℚ :=
  fun j => (push (delta 0) K j + push (delta 1) K j) / 2

/-- Equal-weight pooled terminal law for class {2,3}. -/
def pooled1 (K : Fin 4 → Fin 4 → ℚ) : Fin 4 → ℚ :=
  fun j => (push (delta 2) K j + push (delta 3) K j) / 2

theorem tv_delta01 : tv (delta 0) (delta 1) = 1 := by
  norm_num [tv, delta, Fin.sum_univ_four]

theorem tv_delta23 : tv (delta 2) (delta 3) = 1 := by
  norm_num [tv, delta, Fin.sum_univ_four]

theorem push_flip_delta0 : push (delta 0) flipKernel = delta 2 := by
  funext j
  fin_cases j <;> norm_num [push, delta, flipKernel, Fin.sum_univ_four]

theorem push_flip_delta1 : push (delta 1) flipKernel = delta 3 := by
  funext j
  fin_cases j <;> norm_num [push, delta, flipKernel, Fin.sum_univ_four]

theorem push_flip_delta2 : push (delta 2) flipKernel = delta 0 := by
  funext j
  fin_cases j <;> norm_num [push, delta, flipKernel, Fin.sum_univ_four]

theorem push_flip_delta3 : push (delta 3) flipKernel = delta 1 := by
  funext j
  fin_cases j <;> norm_num [push, delta, flipKernel, Fin.sum_univ_four]

theorem push_classConst_delta0 :
    push (delta 0) classConstKernel =
      fun j => if j = 2 ∨ j = 3 then 1 / 2 else 0 := by
  funext j
  fin_cases j <;>
    norm_num [push, delta, classConstKernel, Fin.sum_univ_four]

theorem push_classConst_delta1 :
    push (delta 1) classConstKernel =
      fun j => if j = 2 ∨ j = 3 then 1 / 2 else 0 := by
  funext j
  fin_cases j <;>
    norm_num [push, delta, classConstKernel, Fin.sum_univ_four]

theorem push_classConst_delta2 :
    push (delta 2) classConstKernel =
      fun j => if j = 0 ∨ j = 1 then 1 / 2 else 0 := by
  funext j
  fin_cases j <;>
    norm_num [push, delta, classConstKernel, Fin.sum_univ_four]

theorem push_classConst_delta3 :
    push (delta 3) classConstKernel =
      fun j => if j = 0 ∨ j = 1 then 1 / 2 else 0 := by
  funext j
  fin_cases j <;>
    norm_num [push, delta, classConstKernel, Fin.sum_univ_four]

/-- Identical per-class pooled terminal law, class {0,1}. -/
theorem pooled0_eq : pooled0 classConstKernel = pooled0 flipKernel := by
  funext j
  fin_cases j <;>
    norm_num [pooled0, push, delta, classConstKernel, flipKernel,
      Fin.sum_univ_four]

/-- Identical per-class pooled terminal law, class {2,3}. -/
theorem pooled1_eq : pooled1 classConstKernel = pooled1 flipKernel := by
  funext j
  fin_cases j <;>
    norm_num [pooled1, push, delta, classConstKernel, flipKernel,
      Fin.sum_univ_four]

/-- TV contraction ratio for the paired laws delta_0, delta_1
(initial TV is 1, so this is the terminal TV). -/
def eta (K : Fin 4 → Fin 4 → ℚ) : ℚ :=
  tv (push (delta 0) K) (push (delta 1) K) / tv (delta 0) (delta 1)

theorem eta_classConst : eta classConstKernel = 0 := by
  rw [eta, push_classConst_delta0, push_classConst_delta1, tv_delta01]
  norm_num [tv]

theorem eta_flip : eta flipKernel = 1 := by
  rw [eta, push_flip_delta0, push_flip_delta1, tv_delta01, tv_delta23]
  norm_num

/-- Non-identification: identical per-class pooled terminal laws,
eta 0 versus eta 1. -/
theorem eta_not_identified_by_per_class_pooled :
    pooled0 classConstKernel = pooled0 flipKernel ∧
    pooled1 classConstKernel = pooled1 flipKernel ∧
    eta classConstKernel = 0 ∧ eta flipKernel = 1 :=
  ⟨pooled0_eq, pooled1_eq, eta_classConst, eta_flip⟩

/-- No bound B < 1 on eta follows from the per-class pooled
terminal laws agreeing with those of the class-constant kernel,
since the flip kernel has the same per-class pooled laws and
eta = 1. -/
theorem no_eta_bound_from_per_class_pooled (B : ℚ) (hB : B < 1) :
    ¬ ∀ K : Fin 4 → Fin 4 → ℚ,
      pooled0 K = pooled0 classConstKernel →
      pooled1 K = pooled1 classConstKernel → eta K ≤ B := by
  intro h
  have hflip := h flipKernel pooled0_eq.symm pooled1_eq.symm
  rw [eta_flip] at hflip
  linarith

/-- Pooled ratio is the S-weighted average of stratum ratios. -/
theorem pooled_ratio_eq_s_weighted (G1 G2 S1 S2 : ℚ)
    (hS1 : S1 ≠ 0) (hS2 : S2 ≠ 0) (hS : S1 + S2 ≠ 0) :
    (G1 + G2) / (S1 + S2) =
      (S1 * (G1 / S1) + S2 * (G2 / S2)) / (S1 + S2) := by
  field_simp

/-- S-weighting changes the estimand: pooled ratio 1/4 versus
unweighted mean of stratum ratios 1/2 in this example, so a
gamma-at-fixed-S / S-conditioned readout is not the pooled gamma. -/
theorem pooled_ratio_ne_unweighted :
    ((1 : ℚ) + 0) / (1 + 3) ≠ ((1 : ℚ) / 1 + 0 / 3) / 2 := by
  norm_num

theorem pooled_ratio_example_values :
    ((1 : ℚ) + 0) / (1 + 3) = 1 / 4 ∧
    ((1 : ℚ) / 1 + 0 / 3) / 2 = 1 / 2 := by
  norm_num

end CollatzConjecture.EtaNonIdentification
