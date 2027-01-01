import Mathlib

/-
Psi/Xi dissipation factorization (abstract) for the part
"Psi Xi dissipation factorization" (lean-b358946a9f20).

Goal text: "Formalize rho formula and heavy-share bound under good
ancestor hypotheses.  Why: Serves noDivergentOrbit/noNontrivialCycle
SG UF-mix StepOnS."

Honest scope: the concrete Psi/Xi/rho definitions and the good
ancestor hypotheses from the source part are not attached.  This
file formalizes the abstract factorization: with nonnegative sibling
weights `w i`, total `W = ∑ w i > 0`, shares `rho i = w i / W`
sum to 1; dissipation factors as `Psi * Xi` with `Xi` the share;
and the heavy-share bound: if a good ancestor carries share at
least `θ`, the remaining share is at most `1 - θ`, and the number
of `θ`-heavy siblings is at most `1 / θ`.  Identification with the
SG setup remains unproved; no callback is discharged.
-/

namespace CollatzConjecture.PsiXiDissipationFactorization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Share (rho) of sibling `i`. -/
noncomputable def rho (w : ι → ℝ) (i : ι) : ℝ :=
  w i / ∑ j, w j

/-- Shares sum to 1 when the total is positive. -/
theorem sum_rho {w : ι → ℝ} (hW : 0 < ∑ j, w j) :
    ∑ i, rho w i = 1 := by
  unfold rho
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hW)

/-- Shares are nonnegative for nonnegative weights. -/
theorem rho_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ j, w j) (i : ι) : 0 ≤ rho w i :=
  div_nonneg (hw i) (le_of_lt hW)

/-- Each share is at most 1. -/
theorem rho_le_one {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ j, w j) (i : ι) : rho w i ≤ 1 := by
  unfold rho
  rw [div_le_one hW]
  exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)

/-- Dissipation factorization: total dissipation `Psi` splits as
`Psi * Xi i` per sibling with `Xi i = rho w i`, and the pieces sum
back to `Psi`. -/
theorem dissipation_factorization {w : ι → ℝ} (hW : 0 < ∑ j, w j)
    (Psi : ℝ) :
    ∑ i, Psi * rho w i = Psi := by
  rw [← Finset.mul_sum, sum_rho hW, mul_one]

/-- Heavy-share bound: if sibling `i` is `θ`-heavy, the combined
share of all other siblings is at most `1 - θ`. -/
theorem others_share_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ j, w j) {i : ι} {θ : ℝ}
    (hheavy : θ ≤ rho w i) :
    ∑ j ∈ Finset.univ \ {i}, rho w j ≤ 1 - θ := by
  have hsum := sum_rho (w := w) hW
  have hsplit : rho w i + ∑ j ∈ Finset.univ \ {i}, rho w j = 1 := by
    rw [Finset.sdiff_singleton_eq_erase, ← hsum]
    exact Finset.add_sum_erase Finset.univ (rho w)
      (Finset.mem_univ i)
  linarith [hsplit, hheavy]

/-- Counting heavy siblings: at most `1 / θ` siblings can each
carry share at least `θ > 0`. -/
theorem card_heavy_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ j, w j) {θ : ℝ} (hθ : 0 < θ)
    (s : Finset ι) (hs : ∀ i ∈ s, θ ≤ rho w i) :
    (s.card : ℝ) ≤ 1 / θ := by
  have h1 : (s.card : ℝ) * θ ≤ ∑ i ∈ s, rho w i := by
    calc (s.card : ℝ) * θ = ∑ _i ∈ s, θ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, rho w i := Finset.sum_le_sum hs
  have h2 : ∑ i ∈ s, rho w i ≤ 1 := by
    rw [← sum_rho (w := w) hW]
    exact Finset.sum_le_univ_sum_of_nonneg
      (fun i => rho_nonneg hw hW i)
  have h3 : (s.card : ℝ) * θ ≤ 1 := le_trans h1 h2
  rw [le_div_iff₀ hθ]
  linarith [h3]

/-- Good-ancestor packaging: under the explicit good-ancestor
hypotheses (positive total, nonnegative weights, ancestor share at
least `θ`), dissipation factors and the residual share is capped. -/
theorem good_ancestor_bound {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ j, w j) {i : ι} {θ Psi : ℝ}
    (hheavy : θ ≤ rho w i) :
    ∑ j, Psi * rho w j = Psi ∧
      ∑ j ∈ Finset.univ \ {i}, rho w j ≤ 1 - θ :=
  ⟨dissipation_factorization hW Psi,
   others_share_le hw hW hheavy⟩

end CollatzConjecture.PsiXiDissipationFactorization
