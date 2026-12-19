import Collatz.Community.Ledger.DyadicMixedCensusCore

/-! Orbit census for the dyadic mixed point `(-1, 504259/32)` at `E = 10`
(Principia findings n-4233f301f7): the targets `21000 ≤ j < 30000`, i.e. the orbits of
`1180979 + 14348907 * j`, checked by kernel reflection in blocks of at most 1000. -/

namespace CollatzConjecture.DyadicMixedCensus

set_option maxRecDepth 100000 in
theorem blockC_21000 : mscan 1048576 21000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockC_22000 : mscan 1048576 22000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockC_23000 : mscan 1048576 23000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockC_24000 : mscan 1048576 24000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockC_25000 : mscan 1048576 25000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockC_26000 : mscan 1048576 26000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockC_27000 : mscan 1048576 27000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockC_28000 : mscan 1048576 28000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockC_29000 : mscan 1048576 29000 1000 = true := by decide +kernel

/-- Targets `21000 ≤ j < 30000`. -/
theorem batchC : ∀ j, 21000 ≤ j → j < 30000 → Safe (1180979 + 14348907 * j) := by
  intro j ha hb
  by_cases c0 : j < 22000
  · exact block_safe ⟨20, by norm_num⟩ blockC_21000 j (by omega) (by omega)
  by_cases c1 : j < 23000
  · exact block_safe ⟨20, by norm_num⟩ blockC_22000 j (by omega) (by omega)
  by_cases c2 : j < 24000
  · exact block_safe ⟨20, by norm_num⟩ blockC_23000 j (by omega) (by omega)
  by_cases c3 : j < 25000
  · exact block_safe ⟨20, by norm_num⟩ blockC_24000 j (by omega) (by omega)
  by_cases c4 : j < 26000
  · exact block_safe ⟨20, by norm_num⟩ blockC_25000 j (by omega) (by omega)
  by_cases c5 : j < 27000
  · exact block_safe ⟨20, by norm_num⟩ blockC_26000 j (by omega) (by omega)
  by_cases c6 : j < 28000
  · exact block_safe ⟨20, by norm_num⟩ blockC_27000 j (by omega) (by omega)
  by_cases c7 : j < 29000
  · exact block_safe ⟨20, by norm_num⟩ blockC_28000 j (by omega) (by omega)
  exact block_safe ⟨20, by norm_num⟩ blockC_29000 j (by omega) (by omega)

#print axioms batchC

end CollatzConjecture.DyadicMixedCensus
