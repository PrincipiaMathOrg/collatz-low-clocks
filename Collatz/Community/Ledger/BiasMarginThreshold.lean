import Mathlib.Tactic

namespace CollatzConjecture.BiasMarginThreshold

theorem bias_of_error {bias limit err : ℚ}
    (hlimit : (121553 : ℚ) / 1000000 ≤ limit)
    (happrox : limit - err ≤ bias)
    (herr : err < (1553 : ℚ) / 1000000) :
    (12 : ℚ) / 100 < bias := by
  linarith

end CollatzConjecture.BiasMarginThreshold
