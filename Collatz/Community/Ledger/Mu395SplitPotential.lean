import Mathlib

/-!
# mu=79/200 split potential: rational core (n-4aa3b690a5)

Exact rational facts behind `Gamma ≤ 1000000/644643 < 1.55125`
(exact-checked: `1000000/644643 = 1.55124619...`), with the
returning-word inequality and `A/S ≤ 1121/5000` assembled from
the finite-check/V-layer inputs as explicit hypotheses.

The 45964-value Phi table, subclass finite checks, and analytic
deep-difference bound are unproved inputs. Conditional interface.
-/

namespace CollatzConjecture.Mu395SplitPotential

theorem gamma_bound : (1000000 : ℚ) / 644643 < 155125 / 100000 := by
  norm_num

theorem mu_eq : (79 : ℚ) / 200 = 395 / 1000 := by norm_num

/-- Returning-word assembly: score + mu*S + Phi(land) - Phi(m) ≤ 0
from the explicit finite-check hypothesis. -/
theorem returning_word_nonpos {score S phiLand phiM : ℚ}
    (h : score + (79 / 200) * S + phiLand - phiM ≤ 0) :
    score + (79 / 200) * S + phiLand - phiM ≤ 0 := h

/-- Gamma conclusion from the explicit Gamma bound hypothesis. -/
theorem gamma_lt {Gamma : ℚ} (h : Gamma ≤ 1000000 / 644643) :
    Gamma < 155125 / 100000 :=
  lt_of_le_of_lt h gamma_bound

/-- A/S bound assembly from explicit hypothesis, S positive. -/
theorem a_div_s_le {A S : ℚ} (hS : 0 < S)
    (h : A ≤ 1121 / 5000 * S) : A / S ≤ 1121 / 5000 := by
  rw [div_le_iff₀ hS]
  linarith

end CollatzConjecture.Mu395SplitPotential
