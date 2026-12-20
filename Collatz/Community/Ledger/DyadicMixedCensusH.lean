import Collatz.Community.Ledger.DyadicMixedCensusCore

/-! Orbit census for the dyadic mixed point `(-1, 504259/32)` at `E = 10`
(Principia findings n-4233f301f7): the targets `66000 ≤ j < 75000`, i.e. the orbits of
`1180979 + 14348907 * j`, checked by kernel reflection in blocks of at most 1000. -/

namespace CollatzConjecture.DyadicMixedCensus

set_option maxRecDepth 100000 in
theorem blockH_66000 : mscan 2097152 66000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockH_67000 : mscan 2097152 67000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockH_68000 : mscan 2097152 68000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockH_69000 : mscan 2097152 69000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockH_70000 : mscan 2097152 70000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockH_71000 : mscan 2097152 71000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockH_72000 : mscan 2097152 72000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockH_73000 : mscan 2097152 73000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockH_74000 : mscan 2097152 74000 1000 = true := by decide +kernel

/-- Targets `66000 ≤ j < 75000`. -/
theorem batchH : ∀ j, 66000 ≤ j → j < 75000 → Safe (1180979 + 14348907 * j) := by
  intro j ha hb
  by_cases c0 : j < 67000
  · exact block_safe ⟨21, by norm_num⟩ blockH_66000 j (by omega) (by omega)
  by_cases c1 : j < 68000
  · exact block_safe ⟨21, by norm_num⟩ blockH_67000 j (by omega) (by omega)
  by_cases c2 : j < 69000
  · exact block_safe ⟨21, by norm_num⟩ blockH_68000 j (by omega) (by omega)
  by_cases c3 : j < 70000
  · exact block_safe ⟨21, by norm_num⟩ blockH_69000 j (by omega) (by omega)
  by_cases c4 : j < 71000
  · exact block_safe ⟨21, by norm_num⟩ blockH_70000 j (by omega) (by omega)
  by_cases c5 : j < 72000
  · exact block_safe ⟨21, by norm_num⟩ blockH_71000 j (by omega) (by omega)
  by_cases c6 : j < 73000
  · exact block_safe ⟨21, by norm_num⟩ blockH_72000 j (by omega) (by omega)
  by_cases c7 : j < 74000
  · exact block_safe ⟨21, by norm_num⟩ blockH_73000 j (by omega) (by omega)
  exact block_safe ⟨21, by norm_num⟩ blockH_74000 j (by omega) (by omega)

#print axioms batchH

end CollatzConjecture.DyadicMixedCensus
