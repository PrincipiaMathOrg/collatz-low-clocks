import Mathlib

namespace CollatzConjecture.H39551CensusBridge

/-- Conditional core: h39551 counting bridge / corrected census.
Automaton soundness, counting bridge, census enumeration and
29-step chart are explicit hypotheses (note n-dc85514017);
this proves census arithmetic and chart assembly only.
Published totals 111671 and 199765/33554432 do NOT match. -/
theorem census_total :
    1 + 5 + 13 + 37 + 80 + 177 + 428 + 903 + 1929 + 4301 + 8789 +
      18697 + 39157 + 79645 + 165184 = 319346 := by norm_num

theorem share_denominator : (2 : ℕ) ^ 32 = 4294967296 := by norm_num

theorem chart_y {v x : ℕ}
    (hx : x = 336818500553 + 7625597484987 * v) :
    243 * x = 81846895634379 + 1853020188851841 * v := by
  rw [hx]; ring

theorem census_of_enumeration {enumeration total : Prop}
    (h : enumeration → total) (he : enumeration) : total := h he

end CollatzConjecture.H39551CensusBridge
