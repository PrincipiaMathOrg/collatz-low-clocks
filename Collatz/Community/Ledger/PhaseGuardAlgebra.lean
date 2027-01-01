import Mathlib

/-! Phase-averaging guard algebra (lean-8feaee8d2c05, lean-d).
Abstract finite/real algebra only: disjoint-support TV, a chi-square
Cauchy form, polynomial survival against rho = 99/100, and the Poisson
ratio identity. Persistence, uniform gamma and StepOnS are NOT
established; no concrete kernel, census or hazard is asserted.
Correction flagged: the Poisson ratio at T = 0 equals 1, so ratio < 1
needs T >= 1 (ratio <= 1 holds for all T). -/

set_option maxRecDepth 8192

namespace PhaseGuardAlgebra

open Finset

/-- (1a) Disjointly supported probability rows have zero overlap. -/
theorem sum_min_eq_zero_of_disjoint {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hdisj : ∀ y, p y = 0 ∨ q y = 0) :
    ∑ y, min (p y) (q y) = 0 := by
  apply Finset.sum_eq_zero
  intro y _
  rcases hdisj y with h | h
  · rw [h]; exact min_eq_left (hq y)
  · rw [h]; exact min_eq_right (hp y)

/-- (1b) Hence total variation, stated as (1/2) ∑ |p - q|, equals 1. -/
theorem tv_eq_one_of_disjoint {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hpsum : ∑ y, p y = 1) (hqsum : ∑ y, q y = 1)
    (hdisj : ∀ y, p y = 0 ∨ q y = 0) :
    (1 / 2 : ℝ) * ∑ y, |p y - q y| = 1 := by
  have hterm : ∀ y : Fin n, |p y - q y| = p y + q y := by
    intro y
    rcases hdisj y with h | h
    · rw [h, zero_sub, abs_neg, abs_of_nonneg (hq y), zero_add]
    · rw [h, sub_zero, abs_of_nonneg (hp y), add_zero]
  rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_add_distrib,
    hpsum, hqsum]
  norm_num

/-- (2) Chi-square Cauchy form: the weighted mean absolute deviation
squared is at most the weighted second moment about 1. The hypotheses
`L i ≥ 0` and `∑ q i * L i = 1` are the consumer's typing; the proof
needs only `q i ≥ 0` and `∑ q i = 1`. -/
theorem chi2_cauchy {n : ℕ} {q L : Fin n → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1)
    (_hL : ∀ i, 0 ≤ L i) (_hmean : ∑ i, q i * L i = 1) :
    (∑ i, q i * |L i - 1|) ^ 2 ≤ ∑ i, q i * (L i - 1) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (q i)) (fun i => Real.sqrt (q i) * |L i - 1|)
  have hprod : ∀ i : Fin n,
      Real.sqrt (q i) * (Real.sqrt (q i) * |L i - 1|) = q i * |L i - 1| := by
    intro i
    rw [← mul_assoc, Real.mul_self_sqrt (hq i)]
  have hsq1 : ∀ i : Fin n, Real.sqrt (q i) ^ 2 = q i :=
    fun i => Real.sq_sqrt (hq i)
  have hsq2 : ∀ i : Fin n,
      (Real.sqrt (q i) * |L i - 1|) ^ 2 = q i * (L i - 1) ^ 2 := by
    intro i
    rw [mul_pow, Real.sq_sqrt (hq i), sq_abs]
  rw [Finset.sum_congr rfl (fun i _ => hprod i),
    Finset.sum_congr rfl (fun i _ => hsq1 i),
    Finset.sum_congr rfl (fun i _ => hsq2 i), hqsum, one_mul] at hcs
  exact hcs

/-- (3a) Polynomial survival S_T = 1/(T+1): with a_T := -log S_T,
a_T / T = log (T+1) / T for T ≥ 1. -/
theorem poly_survival_slope {T : ℕ} (hT : 1 ≤ T) :
    (-Real.log (1 / ((T : ℝ) + 1))) / (T : ℝ)
      = Real.log ((T : ℝ) + 1) / (T : ℝ) := by
  have hpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  rw [one_div, Real.log_inv, neg_neg]

/-- (3b) At T = 1000 polynomial survival beats rho^T, rho = 99/100,
by a factor above 20. Proof via log (99/100) ≤ -1/100 and
exp 10 > (27/10)^10 > 20020, not by expanding the 1000th power. -/
theorem poly_survival_beats_rho :
    (20 : ℝ) < (1 / 1001) / (99 / 100 : ℝ) ^ 1000 := by
  have hexp10 : (20020 : ℝ) < Real.exp 10 := by
    have h1 : (27 / 10 : ℝ) < Real.exp 1 := by
      have h := Real.exp_one_gt_d9
      norm_num at h ⊢
      linarith
    have hpow : (27 / 10 : ℝ) ^ 10 < Real.exp 1 ^ 10 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hexp : Real.exp 1 ^ 10 = Real.exp 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hnum : (20020 : ℝ) < (27 / 10) ^ 10 := by
      have ha4 : (53 : ℝ) < (27 / 10) ^ 4 := by
        calc (53 : ℝ) < (729 / 100) ^ 2 := by norm_num
          _ = (27 / 10) ^ 4 := by ring
      have ha5 : (143 : ℝ) < (27 / 10) ^ 5 := by
        calc (143 : ℝ) < 53 * (27 / 10) := by norm_num
          _ < (27 / 10) ^ 4 * (27 / 10) :=
              mul_lt_mul_of_pos_right ha4 (by norm_num)
          _ = (27 / 10) ^ 5 := by ring
      calc (20020 : ℝ) < (143 : ℝ) ^ 2 := by norm_num
        _ < ((27 / 10 : ℝ) ^ 5) ^ 2 :=
            pow_lt_pow_left₀ ha5 (by norm_num) (by norm_num)
        _ = (27 / 10) ^ 10 := by ring
    linarith
  have hlog : Real.log (99 / 100 : ℝ) ≤ -1 / 100 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 99 / 100 by norm_num)
    norm_num at h ⊢
    linarith
  have hrpos : (0 : ℝ) < (99 / 100) ^ 1000 := by positivity
  have hrbound : (99 / 100 : ℝ) ^ 1000 < 1 / 20020 := by
    have h1 : (99 / 100 : ℝ) ^ 1000
        = Real.exp (1000 * Real.log (99 / 100)) := by
      rw [← Real.exp_log (show (0 : ℝ) < (99 / 100) ^ 1000 by positivity),
        Real.log_pow]
      norm_num
    have h2 : Real.exp (1000 * Real.log (99 / 100 : ℝ)) ≤ Real.exp (-10) := by
      apply Real.exp_le_exp.mpr
      linarith
    have h3 : Real.exp (-10 : ℝ) = 1 / Real.exp 10 := by
      rw [Real.exp_neg, one_div]
    have h4 : 1 / Real.exp 10 < 1 / (20020 : ℝ) :=
      one_div_lt_one_div_of_lt (by norm_num) hexp10
    rw [h1]
    linarith
  have hdiv : (1 / 1001 : ℝ) / (1 / 20020) < (1 / 1001) / (99 / 100) ^ 1000 :=
    div_lt_div_of_pos_left (by norm_num) hrpos hrbound
  have h20 : (20 : ℝ) = (1 / 1001) / (1 / 20020) := by
    field_simp
    ring
  linarith

/-- (4a) The Poisson ratio identity. -/
theorem poisson_ratio_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (T : ℕ) :
    (1 - p) ^ T / Real.exp (-p * T)
      = Real.exp ((T : ℝ) * (Real.log (1 - p) + p)) := by
  have hpos : (0 : ℝ) < 1 - p := by linarith
  have h1 : (1 - p) ^ T = Real.exp ((T : ℝ) * Real.log (1 - p)) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [h1, ← Real.exp_sub]
  congr 1
  ring

/-- (4b) The exponent rate is strictly negative. -/
theorem poisson_rate_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.log (1 - p) + p < 0 := by
  have hpos : (0 : ℝ) < 1 - p := by linarith
  have hne : (1 - p) ≠ 1 := by
    intro h
    linarith
  have h := Real.log_lt_sub_one_of_pos hpos hne
  linarith

/-- (4c) Ratio ≤ 1 for all T, and < 1 for T ≥ 1 (at T = 0 it is 1). -/
theorem poisson_ratio_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (T : ℕ) :
    (1 - p) ^ T / Real.exp (-p * T) ≤ 1 := by
  rw [poisson_ratio_eq hp0 hp1 T]
  have hc := poisson_rate_neg hp0 hp1
  have hT : (0 : ℝ) ≤ (T : ℝ) := by positivity
  have : Real.exp ((T : ℝ) * (Real.log (1 - p) + p)) ≤ Real.exp 0 :=
    Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hT hc.le)
  simpa using this

theorem poisson_ratio_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {T : ℕ} (hT : 1 ≤ T) :
    (1 - p) ^ T / Real.exp (-p * T) < 1 := by
  rw [poisson_ratio_eq hp0 hp1 T]
  have hc := poisson_rate_neg hp0 hp1
  have hT' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have : Real.exp ((T : ℝ) * (Real.log (1 - p) + p)) < Real.exp 0 :=
    Real.exp_lt_exp.mpr (mul_neg_of_pos_of_neg (by linarith) hc)
  simpa using this

/-- (4d) The ratio is strictly decreasing in T. -/
theorem poisson_ratio_strictAnti_step {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (T : ℕ) :
    (1 - p) ^ (T + 1) / Real.exp (-p * (T + 1))
      < (1 - p) ^ T / Real.exp (-p * T) := by
  have heq := poisson_ratio_eq hp0 hp1 (T + 1)
  rw [Nat.cast_add, Nat.cast_one] at heq
  rw [heq, poisson_ratio_eq hp0 hp1 T]
  apply Real.exp_lt_exp.mpr
  have hc := poisson_rate_neg hp0 hp1
  nlinarith [hc]

end PhaseGuardAlgebra
