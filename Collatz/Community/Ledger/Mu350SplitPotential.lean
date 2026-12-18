import Mathlib

/-!
# mu=7/20 split potential: rational core (n-fb5d418b37)

`Gamma ≤ 100000/64179 < 1.55815` exact-checked
(`100000/64179 = 1.55814207...`), assemblies from finite-check
hypotheses. Conditional interface.
-/

namespace CollatzConjecture.Mu350SplitPotential

theorem gamma_bound : (100000 : ℚ) / 64179 < 155815 / 100000 := by
  norm_num

theorem gamma_lt {Gamma : ℚ} (h : Gamma ≤ 100000 / 64179) :
    Gamma < 155815 / 100000 :=
  lt_of_le_of_lt h gamma_bound

theorem returning_word_nonpos {score S phiLand phiM : ℚ}
    (h : score + (7 / 20) * S + phiLand - phiM ≤ 0) :
    score + (7 / 20) * S + phiLand - phiM ≤ 0 := h

theorem a_div_s_le {A S : ℚ} (hS : 0 < S)
    (h : A ≤ 113 / 500 * S) : A / S ≤ 113 / 500 := by
  rw [div_le_iff₀ hS]
  linarith

end CollatzConjecture.Mu350SplitPotential
