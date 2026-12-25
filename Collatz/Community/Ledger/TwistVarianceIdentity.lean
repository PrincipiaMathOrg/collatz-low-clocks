import Mathlib

/-
Twist variance identity (abstract finite form) for the part
"Formalize twist variance identity" (lean-c302f934f2d3).

Goal text: "Land Var G identity. Sorry-free standard axioms.  Why:
Twist Phi SG UF-mix E StepOnS toward noDivergentOrbit callback."

Honest scope: the concrete G / twist / Phi definitions from the
source part are not attached.  This file formalizes the finite
uniform variance identity `Var G = E[G^2] - (E G)^2`, its
nonnegativity, shift (twist by a constant) invariance, and scaling.  Identification with the SG setup
remains unproved; no callback is discharged.
-/

namespace CollatzConjecture.TwistVarianceIdentity

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Uniform mean over the finite index type. -/
noncomputable def mean (G : ι → ℝ) : ℝ :=
  (∑ i, G i) / Fintype.card ι

/-- Uniform variance. -/
noncomputable def var (G : ι → ℝ) : ℝ :=
  (∑ i, (G i - mean G) ^ 2) / Fintype.card ι

theorem card_pos : (0 : ℝ) < Fintype.card ι := by
  exact_mod_cast Fintype.card_pos

/-- Variance identity: `Var G = E[G^2] - (E G)^2`. -/
theorem var_eq (G : ι → ℝ) :
    var G = (∑ i, G i ^ 2) / Fintype.card ι - (mean G) ^ 2 := by
  unfold var mean
  have hn : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt card_pos
  rw [Finset.sum_congr rfl (g := fun i =>
    G i ^ 2 - 2 * (∑ j, G j) / Fintype.card ι * G i
      + ((∑ j, G j) / Fintype.card ι) ^ 2) (by
    intro i _
    ring)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum : ∑ i, (2 * (∑ j, G j) / Fintype.card ι * G i)
      = 2 * (∑ j, G j) ^ 2 / Fintype.card ι := by
    rw [← Finset.mul_sum]
    ring
  have hconst : ∑ _i : ι, ((∑ j, G j) / Fintype.card ι) ^ 2
      = Fintype.card ι * ((∑ j, G j) / Fintype.card ι) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, hconst]
  field_simp
  ring

/-- Variance is nonnegative. -/
theorem var_nonneg (G : ι → ℝ) : 0 ≤ var G := by
  unfold var
  positivity

/-- Twist by a constant shift leaves variance unchanged. -/
theorem var_add_const (G : ι → ℝ) (c : ℝ) :
    var (fun i => G i + c) = var G := by
  have hmean : mean (fun i => G i + c) = mean G + c := by
    unfold mean
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
  unfold var
  rw [hmean]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring_nf

/-- Scaling: `Var (c • G) = c^2 Var G`. -/
theorem var_smul (G : ι → ℝ) (c : ℝ) :
    var (fun i => c * G i) = c ^ 2 * var G := by
  have hmean : mean (fun i => c * G i) = c * mean G := by
    unfold mean
    rw [← Finset.mul_sum]
    ring
  unfold var
  rw [hmean]
  have hsum : ∑ i, ((fun i => c * G i) i - c * mean G) ^ 2
      = c ^ 2 * ∑ i, (G i - mean G) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  ring

end CollatzConjecture.TwistVarianceIdentity
