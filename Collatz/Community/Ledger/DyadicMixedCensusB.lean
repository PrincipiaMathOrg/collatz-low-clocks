import Collatz.Community.Ledger.DyadicMixedCensusCore

/-! Orbit census for the dyadic mixed point `(-1, 504259/32)` at `E = 10`
(Principia findings n-4233f301f7): the targets `11000 ≤ j < 21000`, i.e. the orbits of
`1180979 + 14348907 * j`, checked by kernel reflection in blocks of at most 1000. -/

namespace CollatzConjecture.DyadicMixedCensus

set_option maxRecDepth 100000 in
theorem blockB_11000 : mscan 524288 11000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockB_12000 : mscan 524288 12000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockB_13000 : mscan 524288 13000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockB_14000 : mscan 524288 14000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockB_15000 : mscan 524288 15000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockB_16000 : mscan 524288 16000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockB_17000 : mscan 524288 17000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockB_18000 : mscan 524288 18000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockB_19000 : mscan 524288 19000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockB_20000 : mscan 1048576 20000 1000 = true := by decide +kernel

/-- Targets `11000 ≤ j < 21000`. -/
theorem batchB : ∀ j, 11000 ≤ j → j < 21000 → Safe (1180979 + 14348907 * j) := by
  intro j ha hb
  by_cases c0 : j < 12000
  · exact block_safe ⟨19, by norm_num⟩ blockB_11000 j (by omega) (by omega)
  by_cases c1 : j < 13000
  · exact block_safe ⟨19, by norm_num⟩ blockB_12000 j (by omega) (by omega)
  by_cases c2 : j < 14000
  · exact block_safe ⟨19, by norm_num⟩ blockB_13000 j (by omega) (by omega)
  by_cases c3 : j < 15000
  · exact block_safe ⟨19, by norm_num⟩ blockB_14000 j (by omega) (by omega)
  by_cases c4 : j < 16000
  · exact block_safe ⟨19, by norm_num⟩ blockB_15000 j (by omega) (by omega)
  by_cases c5 : j < 17000
  · exact block_safe ⟨19, by norm_num⟩ blockB_16000 j (by omega) (by omega)
  by_cases c6 : j < 18000
  · exact block_safe ⟨19, by norm_num⟩ blockB_17000 j (by omega) (by omega)
  by_cases c7 : j < 19000
  · exact block_safe ⟨19, by norm_num⟩ blockB_18000 j (by omega) (by omega)
  by_cases c8 : j < 20000
  · exact block_safe ⟨19, by norm_num⟩ blockB_19000 j (by omega) (by omega)
  exact block_safe ⟨20, by norm_num⟩ blockB_20000 j (by omega) (by omega)

#print axioms batchB

end CollatzConjecture.DyadicMixedCensus
