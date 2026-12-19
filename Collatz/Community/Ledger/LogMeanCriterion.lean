import Mathlib

/-!
# Log-mean / capped product criterion (avg-m repair)

Source: auditor GAP `n-77a4a41c42`, repair `n-a3875d9ac6`,
delegate `lean-4193c74afa1e`. Mirror:
`audit/verify_lean_f_logmean.py`.

The bare-average criterion `avg u < 0.369` does not imply a
product bound (counterexample numbers below). The correct
forms, for `u : Fin R → Real`, `0 <= u j < 1`, `p in (0,1)`:

(a) `prod_j (1 - u j) = exp (-sum_j -log (1 - u j))`, and
    `prod_j (1 - u j) > p ^ R` iff
    `(1 / R) * sum_j -log (1 - u j) < -log p`.
(b) Capped form: if `u j <= mbar < 1` for all `j` and
    `0 < mbar`, then
    `sum_j -log (1 - u j) <= (sum_j u j) / mbar * (-log (1 - mbar))`
    (secant bound for `-log (1 - u)` on `[0, mbar]`, from
    concavity of `log`), hence
    `avg u < mbar * (-log p) / (-log (1 - mbar))` implies
    `prod_j (1 - u j) > p ^ R`.
(c) Counterexample numbers: half `u = 0.738`, half `u = 0` has
    average `0.369` but per-factor geometric mean
    `sqrt (0.262) < 0.512 < 0.631`.

Not proved: any probability/`m_t` instantiation, flag-tail
theta bound, S cover / StepOnS, or Collatz. No axioms beyond
the standard ones.
-/

namespace CollatzConjecture.LogMeanCriterion

open Finset

variable {R : Nat} {u : Fin R → Real}

/-- (a) Product as exponential of the log-mean sum. -/
theorem prod_eq_exp (hu : ∀ j, u j < 1) :
    ∏ j, (1 - u j) = Real.exp (-∑ j, -Real.log (1 - u j)) := by
  rw [← Finset.sum_neg_distrib]
  simp only [neg_neg]
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [Real.exp_log (by linarith [hu j])]

/-- (a) Log-mean criterion, iff form. -/
theorem prod_gt_iff (hR : 1 ≤ R) (hu : ∀ j, u j < 1)
    {p : Real} (hp0 : 0 < p) :
    p ^ R < ∏ j, (1 - u j)
      ↔ (1 / R) * ∑ j, -Real.log (1 - u j) < -Real.log p := by
  have hR' : (0 : Real) < R := by exact_mod_cast hR
  have hprod : 0 < ∏ j, (1 - u j) :=
    Finset.prod_pos fun j _ => by linarith [hu j]
  have hlogprod : Real.log (∏ j, (1 - u j))
      = -∑ j, -Real.log (1 - u j) := by
    rw [Real.log_prod (fun j _ => ne_of_gt (by linarith [hu j]))]
    rw [Finset.sum_neg_distrib, neg_neg]
  constructor
  · intro h
    have hlog : Real.log (p ^ R) < Real.log (∏ j, (1 - u j)) :=
      Real.log_lt_log (by positivity) h
    rw [Real.log_pow, hlogprod] at hlog
    have : (R : Real) * Real.log p
        < -∑ j, -Real.log (1 - u j) := by exact_mod_cast hlog
    rw [one_div, inv_mul_lt_iff₀ hR']
    linarith
  · intro h
    rw [one_div, inv_mul_lt_iff₀ hR'] at h
    have hlog : Real.log (p ^ R) < Real.log (∏ j, (1 - u j)) := by
      rw [Real.log_pow, hlogprod]
      have : (R : Real) * Real.log p
          < -∑ j, -Real.log (1 - u j) := by linarith
      exact_mod_cast this
    exact (Real.log_lt_log_iff (by positivity) hprod).mp hlog

/-- Secant bound for `-log (1 - u)` on `[0, mbar]`. -/
theorem neg_log_one_sub_le {x mbar : Real}
    (hx0 : 0 ≤ x) (hx : x ≤ mbar) (hm0 : 0 < mbar)
    (hm1 : mbar < 1) :
    -Real.log (1 - x) ≤ x / mbar * (-Real.log (1 - mbar)) := by
  set θ := x / mbar with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hx0 hm0.le
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hm0]
    exact hx
  have harg : (1 - θ) * 1 + θ * (1 - mbar) = 1 - x := by
    rw [hθ]
    field_simp
    ring
  have hpow : (1 - mbar) ^ θ ≤ 1 - x := by
    have h := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := 1 - θ) (w₂ := θ) (p₁ := (1 : Real)) (p₂ := 1 - mbar)
      (by linarith) hθ0 (by norm_num) (by linarith) (by ring)
    simp only [Real.one_rpow, one_mul] at h
    rw [harg] at h
    exact h
  have hlog : θ * Real.log (1 - mbar) ≤ Real.log (1 - x) := by
    have h := Real.log_le_log
      (Real.rpow_pos_of_pos (by linarith) θ) hpow
    rw [Real.log_rpow (by linarith)] at h
    exact h
  linarith

/-- (b) Capped sum bound. -/
theorem sum_neg_log_le (hu0 : ∀ j, 0 ≤ u j)
    {mbar : Real} (hm0 : 0 < mbar) (hm1 : mbar < 1)
    (hu : ∀ j, u j ≤ mbar) :
    ∑ j, -Real.log (1 - u j)
      ≤ (∑ j, u j) / mbar * (-Real.log (1 - mbar)) := by
  calc ∑ j, -Real.log (1 - u j)
      ≤ ∑ j, u j / mbar * (-Real.log (1 - mbar)) :=
        Finset.sum_le_sum fun j _ =>
          neg_log_one_sub_le (hu0 j) (hu j) hm0 hm1
    _ = (∑ j, u j) / mbar * (-Real.log (1 - mbar)) := by
        rw [← Finset.sum_mul, ← Finset.sum_div]

/-- (b) Capped-average criterion implies the product bound. -/
theorem prod_gt_of_capped_avg (hR : 1 ≤ R)
    (hu0 : ∀ j, 0 ≤ u j) {mbar p : Real}
    (hm0 : 0 < mbar) (hm1 : mbar < 1) (hu : ∀ j, u j ≤ mbar)
    (hp0 : 0 < p)
    (havg : (∑ j, u j) / R
      < mbar * (-Real.log p) / (-Real.log (1 - mbar))) :
    p ^ R < ∏ j, (1 - u j) := by
  have hR' : (0 : Real) < R := by exact_mod_cast hR
  have hC : 0 < -Real.log (1 - mbar) := by
    rw [neg_pos]
    exact Real.log_neg (by linarith) (by linarith)
  rw [prod_gt_iff hR (fun j => lt_of_le_of_lt (hu j) hm1) hp0]
  have hsum := sum_neg_log_le hu0 hm0 hm1 hu
  have h1 : (1 / R) * ∑ j, -Real.log (1 - u j)
      ≤ ((∑ j, u j) / R) * ((-Real.log (1 - mbar)) / mbar) := by
    have := mul_le_mul_of_nonneg_left hsum (by positivity :
      (0 : Real) ≤ 1 / R)
    calc (1 / R) * ∑ j, -Real.log (1 - u j)
        ≤ (1 / R) * ((∑ j, u j) / mbar
            * (-Real.log (1 - mbar))) := this
      _ = ((∑ j, u j) / R)
            * ((-Real.log (1 - mbar)) / mbar) := by ring
  refine lt_of_le_of_lt h1 ?_
  rw [lt_div_iff₀ hC] at havg
  have h2 : ((∑ j, u j) / R) * (-Real.log (1 - mbar))
      < mbar * (-Real.log p) := havg
  have hregroup : ((∑ j, u j) / R) * ((-Real.log (1 - mbar)) / mbar)
      = (((∑ j, u j) / R) * (-Real.log (1 - mbar))) / mbar := by
    ring
  rw [hregroup, div_lt_iff₀ hm0]
  nlinarith [h2]

/-- (c) Counterexample numbers for the bare-average criterion. -/
theorem counterexample_numbers :
    (738 / 1000 + 0) / 2 = 369 / 1000
    ∧ Real.sqrt (262 / 1000) < 512 / 1000
    ∧ (512 : Real) / 1000 < 631 / 1000 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

end CollatzConjecture.LogMeanCriterion
