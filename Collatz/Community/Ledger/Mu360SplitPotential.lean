import Mathlib

/-!
# mu=9/25 split potential: rational core (n-99c9e2d256)

`Gamma ≤ 125000/80303 < 1.55661` exact-checked
(`125000/80303 = 1.55660436...`), returning-word/A-S assemblies
from finite-check hypotheses. Conditional interface.
-/

namespace CollatzConjecture.Mu360SplitPotential

theorem gamma_bound : (125000 : ℚ) / 80303 < 155661 / 100000 := by
  norm_num

theorem gamma_lt {Gamma : ℚ} (h : Gamma ≤ 125000 / 80303) :
    Gamma < 155661 / 100000 :=
  lt_of_le_of_lt h gamma_bound

theorem returning_word_nonpos {score S phiLand phiM : ℚ}
    (h : score + (9 / 25) * S + phiLand - phiM ≤ 0) :
    score + (9 / 25) * S + phiLand - phiM ≤ 0 := h

theorem a_div_s_le {A S : ℚ} (hS : 0 < S)
    (h : A ≤ 141 / 625 * S) : A / S ≤ 141 / 625 := by
  rw [div_le_iff₀ hS]
  linarith

end CollatzConjecture.Mu360SplitPotential
