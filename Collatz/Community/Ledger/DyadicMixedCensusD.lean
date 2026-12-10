import Collatz.Community.Ledger.DyadicMixedCensusCore

/-! Orbit census for the dyadic mixed point `(-1, 504259/32)` at `E = 10`
(Principia findings n-4233f301f7): the targets `30000 ≤ j < 39000`, i.e. the orbits of
`1180979 + 14348907 * j`, checked by kernel reflection in blocks of at most 1000. -/

namespace CollatzConjecture.DyadicMixedCensus

set_option maxRecDepth 100000 in
theorem blockD_30000 : mscan 1048576 30000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockD_31000 : mscan 1048576 31000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockD_32000 : mscan 1048576 32000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockD_33000 : mscan 1048576 33000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockD_34000 : mscan 1048576 34000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockD_35000 : mscan 1048576 35000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockD_36000 : mscan 1048576 36000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockD_37000 : mscan 1048576 37000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockD_38000 : mscan 1048576 38000 1000 = true := by decide +kernel

/-- Targets `30000 ≤ j < 39000`. -/
theorem batchD : ∀ j, 30000 ≤ j → j < 39000 → Safe (1180979 + 14348907 * j) := by
  intro j ha hb
  by_cases c0 : j < 31000
  · exact block_safe ⟨20, by norm_num⟩ blockD_30000 j (by omega) (by omega)
  by_cases c1 : j < 32000
  · exact block_safe ⟨20, by norm_num⟩ blockD_31000 j (by omega) (by omega)
  by_cases c2 : j < 33000
  · exact block_safe ⟨20, by norm_num⟩ blockD_32000 j (by omega) (by omega)
  by_cases c3 : j < 34000
  · exact block_safe ⟨20, by norm_num⟩ blockD_33000 j (by omega) (by omega)
  by_cases c4 : j < 35000
  · exact block_safe ⟨20, by norm_num⟩ blockD_34000 j (by omega) (by omega)
  by_cases c5 : j < 36000
  · exact block_safe ⟨20, by norm_num⟩ blockD_35000 j (by omega) (by omega)
  by_cases c6 : j < 37000
  · exact block_safe ⟨20, by norm_num⟩ blockD_36000 j (by omega) (by omega)
  by_cases c7 : j < 38000
  · exact block_safe ⟨20, by norm_num⟩ blockD_37000 j (by omega) (by omega)
  exact block_safe ⟨20, by norm_num⟩ blockD_38000 j (by omega) (by omega)

#print axioms batchD

end CollatzConjecture.DyadicMixedCensus
