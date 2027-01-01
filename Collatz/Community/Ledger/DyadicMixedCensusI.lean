import Collatz.Community.Ledger.DyadicMixedCensusCore

/-! Orbit census for the dyadic mixed point `(-1, 504259/32)` at `E = 10`
(Principia findings n-4233f301f7): the targets `75000 ≤ j < 84049`, i.e. the orbits of
`1180979 + 14348907 * j`, checked by kernel reflection in blocks of at most 1000. -/

namespace CollatzConjecture.DyadicMixedCensus

set_option maxRecDepth 100000 in
theorem blockI_75000 : mscan 2097152 75000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockI_76000 : mscan 2097152 76000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockI_77000 : mscan 4194304 77000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockI_78000 : mscan 4194304 78000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockI_79000 : mscan 4194304 79000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockI_80000 : mscan 4194304 80000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockI_81000 : mscan 4194304 81000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockI_82000 : mscan 4194304 82000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockI_83000 : mscan 4194304 83000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockI_84000 : mscan 4194304 84000 49 = true := by decide +kernel

/-- Targets `75000 ≤ j < 84049`. -/
theorem batchI : ∀ j, 75000 ≤ j → j < 84049 → Safe (1180979 + 14348907 * j) := by
  intro j ha hb
  by_cases c0 : j < 76000
  · exact block_safe ⟨21, by norm_num⟩ blockI_75000 j (by omega) (by omega)
  by_cases c1 : j < 77000
  · exact block_safe ⟨21, by norm_num⟩ blockI_76000 j (by omega) (by omega)
  by_cases c2 : j < 78000
  · exact block_safe ⟨22, by norm_num⟩ blockI_77000 j (by omega) (by omega)
  by_cases c3 : j < 79000
  · exact block_safe ⟨22, by norm_num⟩ blockI_78000 j (by omega) (by omega)
  by_cases c4 : j < 80000
  · exact block_safe ⟨22, by norm_num⟩ blockI_79000 j (by omega) (by omega)
  by_cases c5 : j < 81000
  · exact block_safe ⟨22, by norm_num⟩ blockI_80000 j (by omega) (by omega)
  by_cases c6 : j < 82000
  · exact block_safe ⟨22, by norm_num⟩ blockI_81000 j (by omega) (by omega)
  by_cases c7 : j < 83000
  · exact block_safe ⟨22, by norm_num⟩ blockI_82000 j (by omega) (by omega)
  by_cases c8 : j < 84000
  · exact block_safe ⟨22, by norm_num⟩ blockI_83000 j (by omega) (by omega)
  exact block_safe ⟨22, by norm_num⟩ blockI_84000 j (by omega) (by omega)

#print axioms batchI

end CollatzConjecture.DyadicMixedCensus
