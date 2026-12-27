import Mathlib

open Filter Topology Finset

/-!
Portfolio block criterion and grade-protection exponential step.

Staged abstract core:
(1) Dyadic block identity `log a_{2^k} = log a_1 + sum_{j<k} log(1-q_{2^j})`
    for `q_t = 1 - a_{2t}/a_t`, and the Cesaro exponent limit: if the
    average of `-log(1-q_{2^j})` tends to `L` then
    `log a_{2^k} / k` tends to `-L` (in particular `L = (3/4) log 2`
    gives exponent `-3/4` in base 2).  The Theta formulation is replaced
    by this explicit exponent limit, as the part allows.
(2) Pointwise exponential supermartingale step for increments in
    `[-1,1]`: `exp(-lambda*xi) <= cosh lambda - xi * sinh lambda`, and
    `cosh lambda <= exp(lambda^2/2)`.  These are the ingredients of the
    Azuma-Hoeffding step; the full martingale protection bound and
    optional stopping are NOT formalized here.

Profile-tightness/hazard (H) and the row-314 callbacks remain unproved.
-/

namespace PortfolioBlockProtection

noncomputable section

/-- Dyadic defect `q_t = 1 - a_{2t}/a_t`. -/
def q (a : ℕ → ℝ) (t : ℕ) : ℝ := 1 - a (2 * t) / a t

theorem one_sub_q {a : ℕ → ℝ} {t : ℕ} (ha : a t ≠ 0) :
    1 - q a t = a (2 * t) / a t := by
  simp [q]

/-- (1) Dyadic block identity. -/
theorem log_dyadic {a : ℕ → ℝ} (ha : ∀ t, 0 < a t) (k : ℕ) :
    Real.log (a (2 ^ k)) =
      Real.log (a 1) + ∑ j ∈ Finset.range k, Real.log (1 - q a (2 ^ j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    have hrhs : Real.log (a 1) +
        ∑ j ∈ Finset.range (k + 1), Real.log (1 - q a (2 ^ j)) =
        Real.log (a (2 ^ k)) + Real.log (1 - q a (2 ^ k)) := by
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    rw [hrhs, h1, one_sub_q (ne_of_gt (ha (2 ^ k))),
      Real.log_div (ne_of_gt (ha _)) (ne_of_gt (ha _))]
    ring

/-- (1) Cesaro exponent limit. -/
theorem exponent_limit {a : ℕ → ℝ} (ha : ∀ t, 0 < a t) {L : ℝ}
    (hL : Tendsto (fun k : ℕ =>
      (∑ j ∈ Finset.range k, -Real.log (1 - q a (2 ^ j))) / k)
      atTop (𝓝 L)) :
    Tendsto (fun k : ℕ => Real.log (a (2 ^ k)) / k) atTop (𝓝 (-L)) := by
  have heq : (fun k : ℕ => Real.log (a (2 ^ k)) / k) =ᶠ[atTop]
      fun k : ℕ => Real.log (a 1) / k -
        (∑ j ∈ Finset.range k, -Real.log (1 - q a (2 ^ j))) / k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [log_dyadic ha k]
    rw [Finset.sum_neg_distrib]
    field_simp
    ring
  refine Tendsto.congr' heq.symm ?_
  have h0 : Tendsto (fun k : ℕ => Real.log (a 1) / k) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  simpa using h0.sub hL

/-- (1) Corollary at the portfolio exponent `L = (3/4) log 2`. -/
theorem exponent_three_quarters {a : ℕ → ℝ} (ha : ∀ t, 0 < a t)
    (hL : Tendsto (fun k : ℕ =>
      (∑ j ∈ Finset.range k, -Real.log (1 - q a (2 ^ j))) / k)
      atTop (𝓝 (3 / 4 * Real.log 2))) :
    Tendsto (fun k : ℕ => Real.log (a (2 ^ k)) / k)
      atTop (𝓝 (-(3 / 4 * Real.log 2))) :=
  exponent_limit ha hL

/-- (2) Pointwise exponential step for increments in `[-1,1]`, by
convexity of `exp` (chord bound between `-lambda` and `lambda`). -/
theorem exp_step {lam xi : ℝ} (hxi : |xi| ≤ 1) :
    Real.exp (-lam * xi) ≤ Real.cosh lam - xi * Real.sinh lam := by
  rw [abs_le] at hxi
  have hw1 : (0:ℝ) ≤ (1 - xi) / 2 := by linarith
  have hw2 : (0:ℝ) ≤ (1 + xi) / 2 := by linarith
  have hconv := (strictConvexOn_exp.convexOn).map_sum_le
    (t := Finset.univ) (w := ![((1 - xi) / 2), ((1 + xi) / 2)])
    (p := ![lam, -lam])
    (by intro i _; fin_cases i <;> simp [hw1, hw2])
    (by simp [Fin.sum_univ_two]; ring)
    (by intro i _; fin_cases i <;> simp)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, smul_eq_mul] at hconv
  have harg : (1 - xi) / 2 * lam + (1 + xi) / 2 * (-lam) = -lam * xi := by ring
  rw [harg] at hconv
  refine hconv.trans_eq ?_
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

/-- (2) `cosh lambda <= exp(lambda^2/2)`, the Azuma variance proxy. -/
theorem cosh_le_exp_half_sq (lam : ℝ) :
    Real.cosh lam ≤ Real.exp (lam ^ 2 / 2) :=
  Real.cosh_le_exp_half_sq lam

/-- (2) Combined step: if the conditional mean increment is zero, the
`xi * sinh lambda` term vanishes in expectation, leaving the
`exp(lambda^2/2)` proxy; stated here pointwise with the mean-zero
correction kept explicit. -/
theorem exp_step_proxy {lam xi : ℝ} (hxi : |xi| ≤ 1) :
    Real.exp (-lam * xi) ≤ Real.exp (lam ^ 2 / 2) - xi * Real.sinh lam :=
  (exp_step hxi).trans (by
    have := cosh_le_exp_half_sq lam
    linarith)

end

end PortfolioBlockProtection
