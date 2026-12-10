import Collatz.Community.Ledger.DyadicMixedCensusCore

/-! Orbit census for the dyadic mixed point `(-1, 504259/32)` at `E = 10`
(Principia findings n-4233f301f7): the targets `39000 ≤ j < 48000`, i.e. the orbits of
`1180979 + 14348907 * j`, checked by kernel reflection in blocks of at most 1000. -/

namespace CollatzConjecture.DyadicMixedCensus

set_option maxRecDepth 100000 in
theorem blockE_39000 : mscan 2097152 39000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockE_40000 : mscan 2097152 40000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockE_41000 : mscan 2097152 41000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockE_42000 : mscan 2097152 42000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockE_43000 : mscan 2097152 43000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockE_44000 : mscan 2097152 44000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockE_45000 : mscan 2097152 45000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockE_46000 : mscan 2097152 46000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockE_47000 : mscan 2097152 47000 1000 = true := by decide +kernel

/-- Targets `39000 ≤ j < 48000`. -/
theorem batchE : ∀ j, 39000 ≤ j → j < 48000 → Safe (1180979 + 14348907 * j) := by
  intro j ha hb
  by_cases c0 : j < 40000
  · exact block_safe ⟨21, by norm_num⟩ blockE_39000 j (by omega) (by omega)
  by_cases c1 : j < 41000
  · exact block_safe ⟨21, by norm_num⟩ blockE_40000 j (by omega) (by omega)
  by_cases c2 : j < 42000
  · exact block_safe ⟨21, by norm_num⟩ blockE_41000 j (by omega) (by omega)
  by_cases c3 : j < 43000
  · exact block_safe ⟨21, by norm_num⟩ blockE_42000 j (by omega) (by omega)
  by_cases c4 : j < 44000
  · exact block_safe ⟨21, by norm_num⟩ blockE_43000 j (by omega) (by omega)
  by_cases c5 : j < 45000
  · exact block_safe ⟨21, by norm_num⟩ blockE_44000 j (by omega) (by omega)
  by_cases c6 : j < 46000
  · exact block_safe ⟨21, by norm_num⟩ blockE_45000 j (by omega) (by omega)
  by_cases c7 : j < 47000
  · exact block_safe ⟨21, by norm_num⟩ blockE_46000 j (by omega) (by omega)
  exact block_safe ⟨21, by norm_num⟩ blockE_47000 j (by omega) (by omega)

#print axioms batchE

end CollatzConjecture.DyadicMixedCensus
