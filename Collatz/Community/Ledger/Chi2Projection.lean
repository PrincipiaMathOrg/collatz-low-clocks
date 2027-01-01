import Mathlib

/- [lean-f] lean-e54abd48da29: chi-square projection to the
   hyperplane E_rho h = 0. Abstract finite-support only, explicit
   hypotheses, no census numbers. Consumer think-50b0c3d97bf3
   (entry hyperplane E h = 0). The nonnegativity of rho is dropped
   for the lower bound / completing-square identity; the projection
   is a probability law under the explicit hypothesis proj >= 0.
   Nothing about Collatz dynamics, gamma, or census data claimed. -/

namespace Chi2Projection

open Finset

/-- Expectation of `h` under a finite law `mu`. -/
noncomputable def expct {n : ℕ} (mu h : Fin n → ℝ) : ℝ :=
  ∑ i, mu i * h i

/-- Chi-square divergence of `rho` from `mu`. -/
noncomputable def chi2 {n : ℕ} (rho mu : Fin n → ℝ) : ℝ :=
  ∑ i, (rho i - mu i) ^ 2 / mu i

/-- Variance of `h` under `mu`, around its `mu`-mean. -/
noncomputable def var {n : ℕ} (mu h : Fin n → ℝ) : ℝ :=
  ∑ i, mu i * (h i - expct mu h) ^ 2

/-- The chi-square projection of `mu` onto `E_rho h = 0`. -/
noncomputable def proj {n : ℕ} (mu h : Fin n → ℝ) (i : Fin n) : ℝ :=
  mu i * (1 - expct mu h * (h i - expct mu h) / var mu h)

section

variable {n : ℕ} {mu h : Fin n → ℝ}
variable (hmu : ∀ i, 0 < mu i) (hsum : ∑ i, mu i = 1)
variable (hV : 0 < var mu h)

theorem sum_mu_mul_sub_mean (hsum : ∑ i, mu i = 1) : ∑ i, mu i * (h i - expct mu h) = 0 := by
  have hterm : ∀ i : Fin n, mu i * (h i - expct mu h)
      = mu i * h i - expct mu h * mu i := fun i => by ring
  have hexp : ∑ i, mu i * h i = expct mu h := rfl
  rw [Finset.sum_congr rfl (fun i _ => hterm i),
    Finset.sum_sub_distrib, ← Finset.mul_sum, hexp, hsum]
  ring

theorem proj_sum (hsum : ∑ i, mu i = 1) : ∑ i, proj mu h i = 1 := by
  have hterm : ∀ i : Fin n, proj mu h i
      = mu i - (expct mu h / var mu h)
          * (mu i * (h i - expct mu h)) := by
    intro i
    unfold proj
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i),
    Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_mu_mul_sub_mean hsum, hsum]
  ring

theorem proj_expct (hsum : ∑ i, mu i = 1) (hV : 0 < var mu h) : expct (proj mu h) h = 0 := by
  have hV' : var mu h ≠ 0 := ne_of_gt hV
  have hcent : ∑ i, mu i * (h i - expct mu h) * h i = var mu h := by
    have hterm : ∀ i : Fin n, mu i * (h i - expct mu h) * h i
        = mu i * (h i - expct mu h) ^ 2
          + expct mu h * (mu i * (h i - expct mu h)) :=
      fun i => by ring
    have hvar : ∑ i, mu i * (h i - expct mu h) ^ 2 = var mu h := rfl
    rw [Finset.sum_congr rfl (fun i _ => hterm i),
      Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_mu_mul_sub_mean hsum, hvar]
    ring
  have hterm : ∀ i : Fin n, proj mu h i * h i
      = mu i * h i - (expct mu h / var mu h)
          * (mu i * (h i - expct mu h) * h i) := by
    intro i
    unfold proj
    ring
  have hexp : ∑ i, mu i * h i = expct mu h := rfl
  show ∑ i, proj mu h i * h i = 0
  rw [Finset.sum_congr rfl (fun i _ => hterm i),
    Finset.sum_sub_distrib, ← Finset.mul_sum, hexp, hcent]
  field_simp
  ring

theorem proj_chi2 (hmu : ∀ i, 0 < mu i) (hV : 0 < var mu h) : chi2 (proj mu h) mu = expct mu h ^ 2 / var mu h := by
  have hV' : var mu h ≠ 0 := ne_of_gt hV
  have hterm : ∀ i : Fin n, (proj mu h i - mu i) ^ 2 / mu i
      = (expct mu h ^ 2 / var mu h ^ 2)
          * (mu i * (h i - expct mu h) ^ 2) := by
    intro i
    have hmui : mu i ≠ 0 := ne_of_gt (hmu i)
    unfold proj
    field_simp
    ring
  have hvar : ∑ i, mu i * (h i - expct mu h) ^ 2 = var mu h := rfl
  show ∑ i, (proj mu h i - mu i) ^ 2 / mu i
      = expct mu h ^ 2 / var mu h
  rw [Finset.sum_congr rfl (fun i _ => hterm i),
    ← Finset.mul_sum, hvar]
  field_simp

/-- Completing-square identity: for every `rho` with total mass 1
and `E_rho h = 0` (no nonnegativity needed), the chi-square
distance splits into the projection value plus the squared
distance to the projection. -/
theorem chi2_eq_proj_add (hmu : ∀ i, 0 < mu i)
    (hsum : ∑ i, mu i = 1) (hV : 0 < var mu h) {rho : Fin n → ℝ}
    (hrho_sum : ∑ i, rho i = 1) (hrho_expct : expct rho h = 0) :
    chi2 rho mu = expct mu h ^ 2 / var mu h
      + ∑ i, (rho i - proj mu h i) ^ 2 / mu i := by
  have hV' : var mu h ≠ 0 := ne_of_gt hV
  have hmid : ∑ i, (rho i - mu i) * (h i - expct mu h)
      = -expct mu h := by
    have hterm : ∀ i : Fin n, (rho i - mu i) * (h i - expct mu h)
        = (rho i * h i - expct mu h * rho i)
          - mu i * (h i - expct mu h) := fun i => by ring
    have hexp : ∑ i, rho i * h i = expct rho h := rfl
    rw [Finset.sum_congr rfl (fun i _ => hterm i),
      Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hexp, hrho_expct, hrho_sum,
      sum_mu_mul_sub_mean hsum]
    ring
  have hexpand : ∑ i, (rho i - proj mu h i) ^ 2 / mu i
      = chi2 rho mu - expct mu h ^ 2 / var mu h := by
    have hterm : ∀ i : Fin n, (rho i - proj mu h i) ^ 2 / mu i
        = (rho i - mu i) ^ 2 / mu i
          + (2 * expct mu h / var mu h)
              * ((rho i - mu i) * (h i - expct mu h))
          + (expct mu h ^ 2 / var mu h ^ 2)
              * (mu i * (h i - expct mu h) ^ 2) := by
      intro i
      have hmui : mu i ≠ 0 := ne_of_gt (hmu i)
      unfold proj
      field_simp
      ring
    have hchi : ∑ i, (rho i - mu i) ^ 2 / mu i = chi2 rho mu := rfl
    have hvar : ∑ i, mu i * (h i - expct mu h) ^ 2 = var mu h := rfl
    rw [Finset.sum_congr rfl (fun i _ => hterm i),
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hchi, hvar, hmid]
    field_simp
    ring
  rw [hexpand]
  ring

/-- The minimum value: every mass-1 `rho` with `E_rho h = 0` has
chi-square at least `(E_mu h)^2 / Var_mu h`, and the projection
attains it, has mass 1, and lies on the hyperplane. -/
theorem projection_min (hmu : ∀ i, 0 < mu i)
    (hsum : ∑ i, mu i = 1) (hV : 0 < var mu h) :
    (∀ rho : Fin n → ℝ, ∑ i, rho i = 1 → expct rho h = 0 →
      expct mu h ^ 2 / var mu h ≤ chi2 rho mu)
    ∧ chi2 (proj mu h) mu = expct mu h ^ 2 / var mu h
    ∧ ∑ i, proj mu h i = 1
    ∧ expct (proj mu h) h = 0 := by
  refine ⟨fun rho hrho_sum hrho_expct => ?_,
    proj_chi2 hmu hV, proj_sum hsum, proj_expct hsum hV⟩
  rw [chi2_eq_proj_add hmu hsum hV hrho_sum hrho_expct]
  have hnonneg : 0 ≤ ∑ i, (rho i - proj mu h i) ^ 2 / mu i :=
    Finset.sum_nonneg (fun i _ =>
      div_nonneg (sq_nonneg _) (le_of_lt (hmu i)))
  linarith

/-- Under the explicit nonnegativity hypothesis, the projection is
a probability law attaining the minimum. -/
theorem proj_is_prob_law (hmu : ∀ i, 0 < mu i)
    (hsum : ∑ i, mu i = 1) (hV : 0 < var mu h) (hproj : ∀ i, 0 ≤ proj mu h i) :
    (∀ i, 0 ≤ proj mu h i) ∧ ∑ i, proj mu h i = 1
    ∧ expct (proj mu h) h = 0
    ∧ chi2 (proj mu h) mu = expct mu h ^ 2 / var mu h :=
  ⟨hproj, proj_sum hsum, proj_expct hsum hV, proj_chi2 hmu hV⟩

/-- Uniqueness: equality in the lower bound forces `rho = proj`. -/
theorem eq_proj_of_chi2_eq (hmu : ∀ i, 0 < mu i)
    (hsum : ∑ i, mu i = 1) (hV : 0 < var mu h) {rho : Fin n → ℝ}
    (hrho_sum : ∑ i, rho i = 1) (hrho_expct : expct rho h = 0)
    (heq : chi2 rho mu = expct mu h ^ 2 / var mu h) :
    rho = proj mu h := by
  have hzero : ∑ i, (rho i - proj mu h i) ^ 2 / mu i = 0 := by
    have hid := chi2_eq_proj_add hmu hsum hV hrho_sum hrho_expct
    rw [heq] at hid
    linarith
  funext i
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => div_nonneg (sq_nonneg _) (le_of_lt (hmu j)))).mp
    hzero i (Finset.mem_univ i)
  have hmui : mu i ≠ 0 := ne_of_gt (hmu i)
  have hsq : (rho i - proj mu h i) ^ 2 = 0 :=
    (div_eq_zero_iff.mp hterm).resolve_right hmui
  have hdiff : rho i - proj mu h i = 0 :=
    (pow_eq_zero_iff (by norm_num)).mp hsq
  linarith

end

end Chi2Projection
