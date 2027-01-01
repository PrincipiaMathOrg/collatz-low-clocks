import Mathlib

/- [lean-f] BACKUP draft for lean-c82233e5aa07 (abstract chi-square
   ellipsoid defect bound, consumer think-50b0c3d97bf3, paper
   n-787e160dc1). Do not submit until ef2d verdict, peer-claim
   recheck, and the part is taken. Explicit hypotheses only; no
   census numbers. Note: the radius form (2) needs 0 <= r explicit
   (the stated implication is false for r < 0); sharpness uses the
   equivalent usable condition r * (mean - lo) <= sqrt var with an
   explicit lower bound lo on f, which also covers mean = lo.
   Nothing about Collatz dynamics, gamma, or census data claimed. -/

namespace ChiSquareEllipsoid

open Finset

/-- Expectation of `f` under a finite law `mu`. -/
noncomputable def expct {n : ℕ} (mu : Fin n → ℝ) (f : Fin n → ℝ) : ℝ :=
  ∑ i, mu i * f i

/-- Chi-square divergence of `mu` from `nu`. -/
noncomputable def chi2 {n : ℕ} (mu nu : Fin n → ℝ) : ℝ :=
  ∑ i, (mu i - nu i) ^ 2 / nu i

/-- Variance of `f` under `nu`, around its `nu`-mean. -/
noncomputable def var {n : ℕ} (nu f : Fin n → ℝ) : ℝ :=
  ∑ i, nu i * (f i - expct nu f) ^ 2

theorem chi2_nonneg {n : ℕ} {mu nu : Fin n → ℝ} (hnu : ∀ i, 0 < nu i) :
    0 ≤ chi2 mu nu := by
  unfold chi2
  exact Finset.sum_nonneg (fun i _ =>
    div_nonneg (sq_nonneg _) (le_of_lt (hnu i)))

theorem var_nonneg {n : ℕ} {nu f : Fin n → ℝ} (hnu : ∀ i, 0 ≤ nu i) :
    0 ≤ var nu f := by
  unfold var
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hnu i) (sq_nonneg _))

/-- The `nu`-centred first moment vanishes for a probability law. -/
theorem sum_nu_mul_sub_mean {n : ℕ} {nu f : Fin n → ℝ}
    (hnu : ∑ i, nu i = 1) :
    ∑ i, nu i * (f i - expct nu f) = 0 := by
  have : ∑ i, nu i * (f i - expct nu f)
      = expct nu f - expct nu f * ∑ i, nu i := by
    rw [Finset.mul_sum]
    unfold expct
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [this, hnu, mul_one, sub_self]

/-- (1) Cauchy-Schwarz ellipsoid bound on the expectation defect. -/
theorem abs_expct_sub_mean_le {n : ℕ} {mu nu f : Fin n → ℝ}
    (hmu : ∑ i, mu i = 1) (hnu1 : ∑ i, nu i = 1)
    (hnu : ∀ i, 0 < nu i) :
    |expct mu f - expct nu f|
      ≤ Real.sqrt (chi2 mu nu) * Real.sqrt (var nu f) := by
  set m : ℝ := expct nu f with hm
  have hdiff : expct mu f - m = ∑ i, (mu i - nu i) * (f i - m) := by
    have hsum : ∑ i, (mu i - nu i) = 0 := by
      rw [Finset.sum_sub_distrib, hmu, hnu1, sub_self]
    have hexp : ∑ i, (mu i - nu i) * (f i - m)
        = ∑ i, (mu i - nu i) * f i := by
      calc ∑ i, (mu i - nu i) * (f i - m)
          = ∑ i, ((mu i - nu i) * f i - m * (mu i - nu i)) :=
            Finset.sum_congr rfl (fun i _ => by ring)
        _ = ∑ i, (mu i - nu i) * f i := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
              mul_zero, sub_zero]
    rw [hexp, hm]
    unfold expct
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => (mu i - nu i) / Real.sqrt (nu i))
    (fun i => Real.sqrt (nu i) * (f i - m))
  have hab : ∀ i : Fin n,
      (mu i - nu i) / Real.sqrt (nu i)
        * (Real.sqrt (nu i) * (f i - m))
        = (mu i - nu i) * (f i - m) := by
    intro i
    have hs : Real.sqrt (nu i) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (hnu i)
    field_simp
  have ha2 : ∀ i : Fin n,
      ((mu i - nu i) / Real.sqrt (nu i)) ^ 2
        = (mu i - nu i) ^ 2 / nu i := by
    intro i
    rw [div_pow, Real.sq_sqrt (le_of_lt (hnu i))]
  have hb2 : ∀ i : Fin n,
      (Real.sqrt (nu i) * (f i - m)) ^ 2
        = nu i * (f i - m) ^ 2 := by
    intro i
    rw [mul_pow, Real.sq_sqrt (le_of_lt (hnu i))]
  rw [Finset.sum_congr rfl (fun i _ => hab i)] at hcs
  rw [Finset.sum_congr rfl (fun i _ => ha2 i)] at hcs
  rw [Finset.sum_congr rfl (fun i _ => hb2 i)] at hcs
  have hsq : (expct mu f - m) ^ 2 ≤ chi2 mu nu * var nu f := by
    rw [hdiff]
    exact hcs
  have hchi : 0 ≤ chi2 mu nu := chi2_nonneg hnu
  calc |expct mu f - expct nu f|
      = Real.sqrt ((expct mu f - m) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt (chi2 mu nu * var nu f) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (chi2 mu nu) * Real.sqrt (var nu f) :=
        Real.sqrt_mul hchi _

/-- (2) Radius form: chi-square at most `r ^ 2` (with `0 ≤ r`
    explicit) and the ellipsoid within the `beta` headroom. -/
theorem abs_expct_le_of_chi2_le {n : ℕ} {mu nu f : Fin n → ℝ}
    {r beta : ℝ}
    (hmu : ∑ i, mu i = 1) (hnu1 : ∑ i, nu i = 1)
    (hnu : ∀ i, 0 < nu i) (hr : 0 ≤ r)
    (hchi : chi2 mu nu ≤ r ^ 2)
    (hhead : |expct nu f| + r * Real.sqrt (var nu f) ≤ beta) :
    |expct mu f| ≤ beta := by
  have h1 := abs_expct_sub_mean_le (f := f) hmu hnu1 hnu
  have hsqrt : Real.sqrt (chi2 mu nu) ≤ r := by
    have h := Real.sqrt_le_sqrt hchi
    rwa [Real.sqrt_sq hr] at h
  have h2 : Real.sqrt (chi2 mu nu) * Real.sqrt (var nu f)
      ≤ r * Real.sqrt (var nu f) :=
    mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
  have h3 : |expct mu f|
      ≤ |expct nu f| + |expct mu f - expct nu f| := by
    have h := abs_add_le (expct nu f) (expct mu f - expct nu f)
    have heq : expct nu f + (expct mu f - expct nu f) = expct mu f := by
      ring
    rw [heq] at h
    exact h
  linarith

/-- Variance zero: `f` is constantly its mean on the support, so
    every probability law has the same expectation. -/
theorem expct_eq_mean_of_var_eq_zero {n : ℕ} {mu nu f : Fin n → ℝ}
    (hmu : ∑ i, mu i = 1) (hnu : ∀ i, 0 < nu i)
    (hvar : var nu f = 0) :
    expct mu f = expct nu f := by
  have hterm : ∀ i : Fin n, nu i * (f i - expct nu f) ^ 2 = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (le_of_lt (hnu i)) (sq_nonneg _))).mp hvar
    exact fun i => h i (Finset.mem_univ i)
  have hf : ∀ i : Fin n, f i = expct nu f := by
    intro i
    have h := hterm i
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 (ne_of_gt (hnu i))
    · have : f i - expct nu f = 0 := pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp h1
      linarith
  unfold expct
  have hcong : ∀ i ∈ Finset.univ, mu i * f i = mu i * expct nu f :=
    fun i _ => by rw [hf i]
  rw [Finset.sum_congr rfl hcong, ← Finset.sum_mul, hmu, one_mul]
  rfl

/-- (3) Sharpness witness, `var > 0` case: the tilted law
    `mu*_i = nu_i * (1 + r * (f_i - mean) / sqrt var)` is a
    probability law with `chi2 = r ^ 2` attaining
    `E = mean + r * sqrt var`, provided `0 ≤ r`, `lo ≤ f`, and
    `r * (mean - lo) ≤ sqrt var` (the usable form of
    `r ≤ sqrt var / (mean - min f)`). -/
theorem sharpness_witness {n : ℕ} {nu f : Fin n → ℝ} {r lo : ℝ}
    (hnu1 : ∑ i, nu i = 1) (hnu : ∀ i, 0 < nu i)
    (hr : 0 ≤ r) (hlo : ∀ i, lo ≤ f i)
    (hvar : 0 < var nu f)
    (hcond : r * (expct nu f - lo) ≤ Real.sqrt (var nu f)) :
    (∀ i, 0 ≤ nu i * (1 + r * (f i - expct nu f)
        / Real.sqrt (var nu f)))
    ∧ ∑ i, nu i * (1 + r * (f i - expct nu f)
        / Real.sqrt (var nu f)) = 1
    ∧ chi2 (fun i => nu i * (1 + r * (f i - expct nu f)
        / Real.sqrt (var nu f))) nu = r ^ 2
    ∧ expct (fun i => nu i * (1 + r * (f i - expct nu f)
        / Real.sqrt (var nu f))) f
        = expct nu f + r * Real.sqrt (var nu f) := by
  set m : ℝ := expct nu f with hm
  set s : ℝ := Real.sqrt (var nu f) with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hvar
  have hs2 : s ^ 2 = var nu f := Real.sq_sqrt (le_of_lt hvar)
  have hmean_lo : lo ≤ m := by
    have h : ∑ i, nu i * lo ≤ ∑ i, nu i * f i :=
      Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hlo i) (le_of_lt (hnu i)))
    rw [← Finset.sum_mul, hnu1, one_mul] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    apply mul_nonneg (le_of_lt (hnu i))
    have h1 : r * (lo - m) ≤ r * (f i - m) :=
      mul_le_mul_of_nonneg_left (by linarith [hlo i]) hr
    have hcond' : -(s) ≤ r * (lo - m) := by
      have heq : r * (lo - m) = -(r * (m - lo)) := by ring
      rw [heq]
      linarith
    have h2 : -(s) ≤ r * (f i - m) := le_trans hcond' h1
    have h3 : -1 ≤ r * (f i - m) / s := by
      rw [le_div_iff₀ hspos]
      linarith
    linarith
  · have hcent := sum_nu_mul_sub_mean hnu1 (nu := nu) (f := f)
    rw [← hm] at hcent
    have hexp : ∑ i, nu i * (1 + r * (f i - m) / s)
        = ∑ i, nu i + (r / s) * ∑ i, nu i * (f i - m) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by
        field_simp)
    rw [hexp, hnu1, hcent, mul_zero, add_zero]
  · unfold chi2
    have hterm : ∀ i : Fin n,
        (nu i * (1 + r * (f i - m) / s) - nu i) ^ 2 / nu i
          = (r ^ 2 / var nu f) * (nu i * (f i - m) ^ 2) := by
      intro i
      have hnu' : nu i ≠ 0 := ne_of_gt (hnu i)
      have hvar' : var nu f ≠ 0 := ne_of_gt hvar
      field_simp
      rw [← hs2]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
    have hv : (∑ i, nu i * (f i - m) ^ 2) ≠ 0 := by
      have hne := ne_of_gt hvar
      unfold var at hne
      rw [← hm] at hne
      exact hne
    unfold var
    rw [← hm]
    field_simp
  · have hcent2 : ∑ i, nu i * (f i - m) * f i = var nu f := by
      have h1 : ∑ i, nu i * (f i - m) * f i
          = ∑ i, nu i * (f i - m) ^ 2
            + m * ∑ i, nu i * (f i - m) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have hcent := sum_nu_mul_sub_mean hnu1 (nu := nu) (f := f)
      rw [← hm] at hcent
      rw [h1, hcent, mul_zero, add_zero]
      rfl
    unfold expct
    have hexp : ∑ i, nu i * (1 + r * (f i - m) / s) * f i
        = ∑ i, nu i * f i
          + (r / s) * ∑ i, nu i * (f i - m) * f i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by
        field_simp)
    rw [hexp, hcent2]
    have hs' : s ≠ 0 := ne_of_gt hspos
    field_simp
    rw [show (∑ i, nu i * f i) = m from rfl, ← hs2]
    ring

#print axioms abs_expct_sub_mean_le
#print axioms abs_expct_le_of_chi2_le
#print axioms expct_eq_mean_of_var_eq_zero
#print axioms sharpness_witness

end ChiSquareEllipsoid
