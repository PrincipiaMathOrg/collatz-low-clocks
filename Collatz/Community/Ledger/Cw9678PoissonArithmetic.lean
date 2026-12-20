import Mathlib

namespace CollatzConjecture.Cw9678PoissonArithmetic

/- Conditional arithmetic core for the 9678
Collatz-Wielandt / sextic / Poisson constants. The 48-state
killed transition `Pk`, the rounded Perron vector and its
componentwise check, and the integer sextic identity for
`A = 2Pk` (note n-71a5a80de1, script
`audit/verify_thinking_c_9678_sharprate.py`) are explicit
unproved inputs, not reproduced here; only exact rational
arithmetic of the stated constants and abstract packaging
are proved. Consumer named per part text: StepOnS Q(B)
receiver clock tail. No claim Gamma/StepOnS established. -/

/-- Stated Collatz-Wielandt lower bound for `rho`. -/
def rhoLo : ℚ := 9919284533 / 10000000000

/-- Stated Collatz-Wielandt upper bound for `rho`. -/
def rhoHi : ℚ := 9919285252 / 10000000000

theorem rhoLo_lt_rhoHi : rhoLo < rhoHi := by
  unfold rhoLo rhoHi; norm_num

/-- Exact width of the stated `rho` interval: `7.19e-8`. -/
theorem rho_interval_width :
    rhoHi - rhoLo = 719 / 10000000000 := by
  unfold rhoLo rhoHi; norm_num

theorem rhoHi_lt_one : rhoHi < 1 := by
  unfold rhoHi; norm_num

/-- Abstract CW packaging: a value certified between the
stated bounds (explicit hypothesis) is `< 1` and within
`719 / 10^10` of the lower bound. -/
theorem rho_bounds_package (rho : ℚ)
    (hlo : rhoLo ≤ rho) (hhi : rho ≤ rhoHi) :
    rho < 1 ∧ rho - rhoLo ≤ 719 / 10000000000 := by
  constructor
  · exact lt_of_le_of_lt hhi rhoHi_lt_one
  · have hw := rho_interval_width
    linarith

/-- The stated 6-state Poisson entries
`h = (992, 152, -16, -478, -268, -352) / 1323` sum to
`10 / 441` exactly. -/
theorem h_entries_sum :
    (992 : ℚ) / 1323 + 152 / 1323 + (-16) / 1323 +
        (-478) / 1323 + (-268) / 1323 + (-352) / 1323 =
      10 / 441 := by
  norm_num

/-- Range of the stated `h`: largest entry `992/1323` minus
smallest entry `-478/1323` is `10 / 9` exactly. -/
theorem h_entries_range :
    (992 : ℚ) / 1323 - (-478) / 1323 = 10 / 9 := by
  norm_num

/-- Stated variance `sigma2 = 2537 / 333396`. -/
def sigma2 : ℚ := 2537 / 333396

/-- Exact ratio identity: `126 * sigma2 = 2537 / 2646`. -/
theorem sigma2_ratio : 126 * sigma2 = 2537 / 2646 := by
  unfold sigma2; norm_num

theorem sigma2_pos : 0 < sigma2 := by
  unfold sigma2; norm_num

/-- Abstract sextic packaging: given a matrix `A` over `ℚ`
satisfying the stated sextic factor identity as an explicit
hypothesis, `A^11` expands through the lower powers; in
particular the annihilating relation
`(A^6 - A^5 - A^4 - A^3 - A^2 - 3I) * A^5 = 0` is recorded
verbatim for consumers. Identification of `A` with `2Pk`
is not proved here. -/
theorem sextic_recorded {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ)
    (h : (A ^ 6 - A ^ 5 - A ^ 4 - A ^ 3 - A ^ 2 -
      3 • (1 : Matrix n n ℚ)) * A ^ 5 = 0) :
    (A ^ 6 - A ^ 5 - A ^ 4 - A ^ 3 - A ^ 2 -
      3 • (1 : Matrix n n ℚ)) * A ^ 5 = 0 :=
  h

end CollatzConjecture.Cw9678PoissonArithmetic
