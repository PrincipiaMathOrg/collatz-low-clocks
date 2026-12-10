import Collatz.Community.Ledger.DyadicMixedCensusCore

/-! Orbit census for the dyadic mixed point `(-1, 504259/32)` at `E = 10`
(Principia findings n-4233f301f7): the targets `0 ≤ j < 11000`, i.e. the orbits of
`1180979 + 14348907 * j`, checked by kernel reflection in blocks of at most 1000. -/

namespace CollatzConjecture.DyadicMixedCensus

set_option maxRecDepth 100000 in
theorem blockA_0 : mscan 4 0 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockA_1000 : mscan 32768 1000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockA_2000 : mscan 65536 2000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockA_3000 : mscan 131072 3000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockA_4000 : mscan 131072 4000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockA_5000 : mscan 262144 5000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockA_6000 : mscan 262144 6000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockA_7000 : mscan 262144 7000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockA_8000 : mscan 262144 8000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockA_9000 : mscan 262144 9000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockA_10000 : mscan 524288 10000 1000 = true := by decide +kernel

/-- Targets `0 ≤ j < 11000`. -/
theorem batchA : ∀ j, 0 ≤ j → j < 11000 → Safe (1180979 + 14348907 * j) := by
  intro j ha hb
  by_cases c0 : j < 1000
  · exact block_safe ⟨2, by norm_num⟩ blockA_0 j (by omega) (by omega)
  by_cases c1 : j < 2000
  · exact block_safe ⟨15, by norm_num⟩ blockA_1000 j (by omega) (by omega)
  by_cases c2 : j < 3000
  · exact block_safe ⟨16, by norm_num⟩ blockA_2000 j (by omega) (by omega)
  by_cases c3 : j < 4000
  · exact block_safe ⟨17, by norm_num⟩ blockA_3000 j (by omega) (by omega)
  by_cases c4 : j < 5000
  · exact block_safe ⟨17, by norm_num⟩ blockA_4000 j (by omega) (by omega)
  by_cases c5 : j < 6000
  · exact block_safe ⟨18, by norm_num⟩ blockA_5000 j (by omega) (by omega)
  by_cases c6 : j < 7000
  · exact block_safe ⟨18, by norm_num⟩ blockA_6000 j (by omega) (by omega)
  by_cases c7 : j < 8000
  · exact block_safe ⟨18, by norm_num⟩ blockA_7000 j (by omega) (by omega)
  by_cases c8 : j < 9000
  · exact block_safe ⟨18, by norm_num⟩ blockA_8000 j (by omega) (by omega)
  by_cases c9 : j < 10000
  · exact block_safe ⟨18, by norm_num⟩ blockA_9000 j (by omega) (by omega)
  exact block_safe ⟨19, by norm_num⟩ blockA_10000 j (by omega) (by omega)

#print axioms batchA

end CollatzConjecture.DyadicMixedCensus
