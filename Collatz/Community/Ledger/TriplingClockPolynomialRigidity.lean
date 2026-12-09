import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-!
# Polynomial semiconjugacies of fixed shortcut words
An ordinary fixed word is an affine map over the rationals. An identity on
an infinite progression extends to a polynomial identity. In coordinates
centered at the two fixed points, only one degree can survive.
-/
namespace CollatzConjecture.TriplingClockPolynomialRigidity
open Polynomial

/-- F in coordinates centered at the source and target fixed points. -/
noncomputable def centered (F : ℚ[X]) (x₀ y₀ : ℚ) : ℚ[X] := F.comp (X+C x₀)-C y₀

private theorem dilation {F : ℚ[X]} {S : Set ℚ} (infinite : S.Infinite) {a b x₀ y₀ : ℚ}
    (intertwines : ∀ x∈S, F.eval (x₀+a*(x-x₀))=y₀+b*(F.eval x-y₀)) :
    (centered F x₀ y₀).comp (C a*X)=C b*(centered F x₀ y₀) := by
  apply Polynomial.eq_of_infinite_eval_eq
  have inj : Set.InjOn (fun x : ℚ => x-x₀) S := by
    intro x _ y _ h
    exact sub_left_inj.mp h
  refine (infinite.image inj).mono ?_
  rintro _ ⟨x,hx,rfl⟩
  change ((centered F x₀ y₀).comp (C a*X)).eval (x-x₀)=(C b*centered F x₀ y₀).eval (x-x₀)
  simp only [centered,eval_comp,eval_mul,eval_C,eval_X,eval_sub,eval_add,sub_add_cancel]
  rw [add_comm (a*(x-x₀)) x₀,intertwines x hx]
  ring

/-- Every nonzero centered coefficient must have the target scaling factor. -/
theorem coefficientSlope {F : ℚ[X]} {S : Set ℚ} (infinite : S.Infinite) {a b x₀ y₀ : ℚ}
    (intertwines : ∀ x∈S, F.eval (x₀+a*(x-x₀))=y₀+b*(F.eval x-y₀))
    {n : ℕ} (coefficient : (centered F x₀ y₀).coeff n≠0) : a^n=b := by
  have h := congrArg (fun f : ℚ[X] => f.coeff n) (dilation infinite intertwines)
  simp only [comp_C_mul_X_coeff,coeff_C_mul] at h
  exact mul_left_cancel₀ coefficient (h.trans (mul_comm b _))

/-- For a positive nonunit source slope the entire centered polynomial is a
single monomial. -/
theorem centeredIsMonomial {F : ℚ[X]} {S : Set ℚ} (infinite : S.Infinite) {a b x₀ y₀ : ℚ}
    (pos : 0<a) (nonunit : a≠1)
    (intertwines : ∀ x∈S, F.eval (x₀+a*(x-x₀))=y₀+b*(F.eval x-y₀))
    {m : ℕ} (coefficient : (centered F x₀ y₀).coeff m≠0) :
    a^m=b ∧ centered F x₀ y₀=monomial m ((centered F x₀ y₀).coeff m) := by
  have slope := coefficientSlope infinite intertwines coefficient
  refine ⟨slope,?_⟩
  ext n
  by_cases equal : m=n
  · subst n
    simp
  · have z : (centered F x₀ y₀).coeff n=0 := by
      by_contra nz
      exact equal ((pow_right_inj₀ pos nonunit).mp
        (slope.trans (coefficientSlope infinite intertwines nz).symm))
    simp [coeff_monomial,equal,z]

#print axioms coefficientSlope
#print axioms centeredIsMonomial
end CollatzConjecture.TriplingClockPolynomialRigidity
