import Mathlib

namespace CollatzConjecture.BlockTvMuCArithmetic

/- Conditional arithmetic core for the 3328 block TV/mu/c
constants at L = 57. The mod-9 chain total-variation sum
bound is an explicit hypothesis (its script audit is not
reproduced here); only the rational arithmetic downstream
of it is proved. No Q(B) claim is made.

Correction recorded: `c ≥ 0.1762` does NOT follow from
`mu ≥ 0.3439` alone: at `mu = 0.3439`,
`c = 57775200 / 327957677 ≈ 0.176167`. The bound
`c ≥ 0.1762` needs `mu ≥ 288930713437 / 840000000000
≈ 0.34396514`. The corrected consequence of `mu ≥ 0.3439`
is `c ≥ 0.1761`. -/

/-- The stationary weights `pi = (8,16,11,4,2,22)/63` sum to 1. -/
theorem pi_sum :
    (8 : ℚ) / 63 + 16 / 63 + 11 / 63 + 4 / 63 + 2 / 63 + 22 / 63 = 1 := by
  norm_num

/-- Hoeffding exponent arithmetic: `2 * 0.08^2 = 0.0128`. -/
theorem hoeffding_exponent :
    2 * ((8 : ℚ) / 100) ^ 2 = 128 / 10000 := by
  norm_num

/-- `mu = (57 * 8 / 63 - sumTV) / 16 ≥ 0.3439` follows from
the explicit total-variation sum bound hypothesis
`sumTV ≤ 22781 / 13125 ≈ 1.73570`. -/
theorem mu_ge_of_sumTV_le (sumTV : ℚ)
    (h : sumTV ≤ 22781 / 13125) :
    (3439 : ℚ) / 10000 ≤ (57 * 8 / 63 - sumTV) / 16 := by
  linarith

/-- The threshold is exact: `mu ≥ 0.3439` holds iff
`sumTV ≤ 22781 / 13125`. -/
theorem mu_ge_iff (sumTV : ℚ) :
    (3439 : ℚ) / 10000 ≤ (57 * 8 / 63 - sumTV) / 16 ↔
      sumTV ≤ 22781 / 13125 := by
  constructor <;> intro h <;> linarith

/-- Corrected `c` bound: from `mu ≥ 0.3439`,
`c = mu / (1 + 114/126 + 0.378937/8) ≥ 0.1761`. -/
theorem c_ge_corrected (mu : ℚ) (hmu : (3439 : ℚ) / 10000 ≤ mu) :
    (1761 : ℚ) / 10000 ≤
      mu / (1 + 114 / 126 + (378937 / 1000000) / 8) := by
  have hden : (0 : ℚ) < 1 + 114 / 126 + (378937 / 1000000) / 8 := by
    norm_num
  rw [le_div_iff₀ hden]
  linarith

/-- The originally stated `c ≥ 0.1762` needs the stronger
hypothesis `mu ≥ 288930713437 / 840000000000 ≈ 0.34396514`;
under that hypothesis it does hold. -/
theorem c_ge_of_mu_ge (mu : ℚ)
    (hmu : (288930713437 : ℚ) / 840000000000 ≤ mu) :
    (1762 : ℚ) / 10000 ≤
      mu / (1 + 114 / 126 + (378937 / 1000000) / 8) := by
  have hden : (0 : ℚ) < 1 + 114 / 126 + (378937 / 1000000) / 8 := by
    norm_num
  rw [le_div_iff₀ hden]
  linarith

/-- Counterexample to the uncorrected implication: at
`mu = 0.3439` exactly, `c < 0.1762`. -/
theorem c_lt_at_mu_eq :
    ((3439 : ℚ) / 10000) /
        (1 + 114 / 126 + (378937 / 1000000) / 8) <
      1762 / 10000 := by
  norm_num

end CollatzConjecture.BlockTvMuCArithmetic
