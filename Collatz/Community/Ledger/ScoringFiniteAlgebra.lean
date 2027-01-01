import Mathlib

/-!
Scoring-rule finite algebra guards (thinking-f), abstract core.

Exact examples: pinball loss at `tau = 9/10` costs `9/10` versus
`1/10` (ratio `9`), and for `T = 0` w.p. `17/20`, `T = 10` w.p.
`3/20` the expected pinball prefers `q = 10` at `tau = 9/10`
(`17/20 < 27/20`) but `q = 0` at `tau = 1/2` (`3/4 < 17/4`);
Brier stays `< 1` at `p = 1/1000` while log loss `log 1000 > 6`;
CRPS of the equiprobable two-point `0/10` forecast at `y = 0` is
`5/2`, versus `5` for the point forecast at the mean and `0` for
point `0`; interval score at `alpha = 1/10` gives `21, 10, 1, 3`
on the stated cases; RPS over three ordered categories gives
`A = 1/2`, `B = 0`, `C = 1/4` with multicategory Brier
`A = 3/2`, `C = 1/2`.

Honest scope: abstract finite algebra only.  Persistence and any
census/phase instantiation are not established here.
-/

namespace CollatzConjecture.ScoringFiniteAlgebra

/-- Pinball (quantile) loss. -/
def pinball (tau q y : ℚ) : ℚ :=
  if y ≥ q then tau * (y - q) else (1 - tau) * (q - y)

/-- Interval score at level `alpha` for interval `[l, u]`, outcome `y`. -/
def intervalScore (alpha l u y : ℚ) : ℚ :=
  (u - l) + (2 / alpha) * max (max (l - y) (y - u)) 0

/-- Ranked probability score, three ordered categories, outcome
category 2 (middle): CDF gaps at the two cuts. -/
def rps3 (p0 p1 _p2 : ℚ) : ℚ := p0 ^ 2 + (p0 + p1 - 1) ^ 2

/-- Multicategory Brier score, three categories, outcome category 2. -/
def brierMC3 (p0 p1 p2 : ℚ) : ℚ :=
  p0 ^ 2 + (p1 - 1) ^ 2 + p2 ^ 2

/-- (1) Pinball asymmetry and tau-dependent optimal forecast. -/
theorem pinball_tau :
    pinball (9 / 10) 0 1 = 9 / 10 ∧
    pinball (9 / 10) 1 0 = 1 / 10 ∧
    pinball (9 / 10) 0 1 / pinball (9 / 10) 1 0 = 9 ∧
    (17 / 20 : ℚ) * pinball (9 / 10) 0 0 +
      (3 / 20) * pinball (9 / 10) 0 10 = 27 / 20 ∧
    (17 / 20 : ℚ) * pinball (9 / 10) 10 0 +
      (3 / 20) * pinball (9 / 10) 10 10 = 17 / 20 ∧
    (17 / 20 : ℚ) * pinball (1 / 2) 0 0 +
      (3 / 20) * pinball (1 / 2) 0 10 = 3 / 4 ∧
    (17 / 20 : ℚ) * pinball (1 / 2) 10 0 +
      (3 / 20) * pinball (1 / 2) 10 10 = 17 / 4 := by
  norm_num [pinball]

/-- (2) Brier bounded, log loss large: `(999/1000)^2 < 1`,
`(3/5)^2 = 9/25`, and `log 1000 > 6`. -/
theorem log_score_unbounded :
    (999 / 1000 : ℚ) ^ 2 = 998001 / 1000000 ∧
    (999 / 1000 : ℚ) ^ 2 < 1 ∧
    (3 / 5 : ℚ) ^ 2 = 9 / 25 ∧
    6 < Real.log 1000 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 1000)]
  have h1 : Real.exp 1 < 2.8 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h6]
  have hpos : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  calc (Real.exp 1) ^ 6 < (2.8 : ℝ) ^ 6 :=
        pow_lt_pow_left₀ h1 hpos (by norm_num)
    _ < 1000 := by norm_num

/-- (3) CRPS: two-point `0/10` at `y = 0` is `5/2`
(`E|X| - (1/2) E|X-X'| = 5 - 5/2`); point `5` is `5`, point `0` is `0`. -/
theorem crps_two_point :
    (5 : ℚ) - (1 / 2) * 5 = 5 / 2 ∧
    |(5 : ℚ) - 0| = 5 ∧ |(0 : ℚ) - 0| = 0 ∧
    (5 : ℚ) / 2 < 5 := by
  norm_num

/-- (4) Interval score at `alpha = 1/10`: `21, 10, 1, 3`. -/
theorem interval_score_cases :
    intervalScore (1 / 10) 0 1 2 = 21 ∧
    intervalScore (1 / 10) 0 10 2 = 10 ∧
    intervalScore (1 / 10) 0 1 1 = 1 ∧
    intervalScore (1 / 10) 0 1 (11 / 10) = 3 := by
  norm_num [intervalScore]

/-- (5) RPS `A = 1/2`, `B = 0`, `C = 1/4`;
multicategory Brier `A = 3/2`, `C = 1/2`. -/
theorem rps_ordinal :
    rps3 (1 / 2) 0 (1 / 2) = 1 / 2 ∧
    rps3 0 1 0 = 0 ∧
    rps3 (1 / 2) (1 / 2) 0 = 1 / 4 ∧
    brierMC3 (1 / 2) 0 (1 / 2) = 3 / 2 ∧
    brierMC3 (1 / 2) (1 / 2) 0 = 1 / 2 := by
  norm_num [rps3, brierMC3]

end CollatzConjecture.ScoringFiniteAlgebra
