import Mathlib.Tactic

/-!
# Side-door residual: exponential decay core

Note n-0f5a46f186: slope-strict side-door residual
`R ~ C * D^(-3/2) * exp (-I*D)` with `I = 0.034688` (the same
large-deviation rate `D(p*‖1/2)`, `p* = ln2/ln3`, as in
`BinomialTailChernoff`), empirical `R40 ≈ 2%`, `R80 ≈ 0.2%`:
exponential, not a `c/D` plateau.  This file formalises the
conditional decay core: a per-step ratio bound `R (D+1) ≤ q * R D`
with `q = 0.966 > exp (-I) ≈ 0.96591` gives `R D ≤ R 0 * q^D`,
and the polynomial factor form.  The ratio bound itself (residue
union / binomial tail input) remains an explicit hypothesis.
-/

namespace CollatzConjecture.SideDoorExponential

theorem geom_bound {R : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ D, R (D + 1) ≤ q * R D) (hR : ∀ D, 0 ≤ R D) (D : ℕ) :
    R D ≤ R 0 * q ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    calc R (D + 1) ≤ q * R D := hstep D
      _ ≤ q * (R 0 * q ^ D) := mul_le_mul_of_nonneg_left ih hq
      _ = R 0 * q ^ (D + 1) := by
          rw [pow_succ]
          ring

/-- At `q = 0.966`, forty steps give a factor below `0.26`, eighty
below `0.07`: exponential decay, no plateau. -/
theorem q_pow_bounds :
    (0.966 : ℝ) ^ 40 ≤ 0.26 ∧ (0.966 : ℝ) ^ 80 ≤ 0.07 := by
  constructor <;> norm_num

/-- Polynomial-times-exponential form is monotone in the constant. -/
theorem poly_exp_form {R C D : ℝ} {n : ℕ}
    (hR : R ≤ C * D * (0.966 : ℝ) ^ n) (hC : C ≤ 1) (hD : 0 ≤ D) :
    R ≤ D * (0.966 : ℝ) ^ n := by
  apply le_trans hR
  have hpow : (0 : ℝ) ≤ (0.966 : ℝ) ^ n := by positivity
  have : C * D ≤ 1 * D := mul_le_mul_of_nonneg_right hC hD
  calc C * D * (0.966 : ℝ) ^ n ≤ 1 * D * (0.966 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right this hpow
    _ = D * (0.966 : ℝ) ^ n := by ring

#print axioms geom_bound
#print axioms q_pow_bounds

end CollatzConjecture.SideDoorExponential
