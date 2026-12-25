import Collatz.Community.Ledger.DyadicMixedCensusCore

/-! Orbit census for the dyadic mixed point `(-1, 504259/32)` at `E = 10`
(Principia findings n-4233f301f7): the targets `57000 ≤ j < 66000`, i.e. the orbits of
`1180979 + 14348907 * j`, checked by kernel reflection in blocks of at most 1000. -/

namespace CollatzConjecture.DyadicMixedCensus

set_option maxRecDepth 100000 in
theorem blockG_57000 : mscan 2097152 57000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockG_58000 : mscan 2097152 58000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockG_59000 : mscan 2097152 59000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockG_60000 : mscan 2097152 60000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockG_61000 : mscan 2097152 61000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockG_62000 : mscan 2097152 62000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockG_63000 : mscan 2097152 63000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockG_64000 : mscan 2097152 64000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockG_65000 : mscan 2097152 65000 1000 = true := by decide +kernel

/-- Targets `57000 ≤ j < 66000`. -/
theorem batchG : ∀ j, 57000 ≤ j → j < 66000 → Safe (1180979 + 14348907 * j) := by
  intro j ha hb
  by_cases c0 : j < 58000
  · exact block_safe ⟨21, by norm_num⟩ blockG_57000 j (by omega) (by omega)
  by_cases c1 : j < 59000
  · exact block_safe ⟨21, by norm_num⟩ blockG_58000 j (by omega) (by omega)
  by_cases c2 : j < 60000
  · exact block_safe ⟨21, by norm_num⟩ blockG_59000 j (by omega) (by omega)
  by_cases c3 : j < 61000
  · exact block_safe ⟨21, by norm_num⟩ blockG_60000 j (by omega) (by omega)
  by_cases c4 : j < 62000
  · exact block_safe ⟨21, by norm_num⟩ blockG_61000 j (by omega) (by omega)
  by_cases c5 : j < 63000
  · exact block_safe ⟨21, by norm_num⟩ blockG_62000 j (by omega) (by omega)
  by_cases c6 : j < 64000
  · exact block_safe ⟨21, by norm_num⟩ blockG_63000 j (by omega) (by omega)
  by_cases c7 : j < 65000
  · exact block_safe ⟨21, by norm_num⟩ blockG_64000 j (by omega) (by omega)
  exact block_safe ⟨21, by norm_num⟩ blockG_65000 j (by omega) (by omega)

#print axioms batchG

end CollatzConjecture.DyadicMixedCensus
