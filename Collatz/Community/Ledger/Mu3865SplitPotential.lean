import Mathlib

/-!
# mu=3865/10000 split potential: rational core (n-b56118d49e)

Exact rational facts behind `Gamma ≤ 10000000/6441041 < 1.55255`
(exact-checked: `10000000/6441041 = 1.55254406...`), with the
returning-word inequality and `A/S ≤ 11227/50000` assembled from
finite-check/V-layer inputs as explicit hypotheses.

Phi table, finite check (45940 starts), and analytic deep bound
are unproved inputs. Conditional interface.
-/

namespace CollatzConjecture.Mu3865SplitPotential

theorem gamma_bound : (10000000 : ℚ) / 6441041 < 155255 / 100000 := by
  norm_num

theorem gamma_lt {Gamma : ℚ} (h : Gamma ≤ 10000000 / 6441041) :
    Gamma < 155255 / 100000 :=
  lt_of_le_of_lt h gamma_bound

theorem returning_word_nonpos {score S phiLand phiM : ℚ}
    (h : score + (3865 / 10000) * S + phiLand - phiM ≤ 0) :
    score + (3865 / 10000) * S + phiLand - phiM ≤ 0 := h

theorem a_div_s_le {A S : ℚ} (hS : 0 < S)
    (h : A ≤ 11227 / 50000 * S) : A / S ≤ 11227 / 50000 := by
  rw [div_le_iff₀ hS]
  linarith

end CollatzConjecture.Mu3865SplitPotential
