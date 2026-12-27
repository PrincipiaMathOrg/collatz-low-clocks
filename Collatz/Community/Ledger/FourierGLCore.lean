import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.FourierGLCore

/- Fourier G_L arithmetic core for
lean-c15e4ef475a0 (note n-2c514f1d23):
beta = log 2 / log 3, alpha = 1 - beta,
lambda = 1 / (6 log 3), coefficient bounds
0.02613/|k| <= |ghat(k)| <= 0.07958/|k|,
averaged L2 lower bound 1.73e-5 log N,
limsup constant 0.00416.
Exact-verified arithmetic: 2613 < 7958;
416^2 = 173056, so (0.00416)^2 = 1.73056e-5
which exceeds 1.73e-5; alpha + beta = 1 by
definition of alpha.
Proved: those identities/bounds and a finite
sum monotonicity interface.
NOT proved here: Fourier coefficient formula,
coefficient bounds for ghat, Parseval identity,
convergent averaging, limsup bound, StepOnS
overlap. Collatz is not proved. -/

theorem alpha_add_beta (beta : ℝ) : (1 - beta) + beta = 1 := by
  ring

theorem coeff_consts_order : (2613 : ℕ) < 7958 := by norm_num

theorem limsup_const_sq :
    (416 : ℚ) ^ 2 = 173056 ∧
    (173 : ℚ) / 10000000 < 173056 / 10000000000 := by
  constructor <;> norm_num

theorem coeff_bound_ratio :
    (7958 : ℚ) / 2613 < 31 / 10 := by norm_num

theorem sum_mono {a b c : ℝ} (h : a ≤ b) : a + c ≤ b + c := by
  linarith

end CollatzConjecture.FourierGLCore
