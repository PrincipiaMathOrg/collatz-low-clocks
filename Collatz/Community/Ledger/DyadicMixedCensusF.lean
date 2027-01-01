import Collatz.Community.Ledger.DyadicMixedCensusCore

/-! Orbit census for the dyadic mixed point `(-1, 504259/32)` at `E = 10`
(Principia findings n-4233f301f7): the targets `48000 ≤ j < 57000`, i.e. the orbits of
`1180979 + 14348907 * j`, checked by kernel reflection in blocks of at most 1000. -/

namespace CollatzConjecture.DyadicMixedCensus

set_option maxRecDepth 100000 in
theorem blockF_48000 : mscan 2097152 48000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockF_49000 : mscan 2097152 49000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockF_50000 : mscan 2097152 50000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockF_51000 : mscan 2097152 51000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockF_52000 : mscan 2097152 52000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockF_53000 : mscan 2097152 53000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockF_54000 : mscan 2097152 54000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockF_55000 : mscan 2097152 55000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem blockF_56000 : mscan 2097152 56000 1000 = true := by decide +kernel

/-- Targets `48000 ≤ j < 57000`. -/
theorem batchF : ∀ j, 48000 ≤ j → j < 57000 → Safe (1180979 + 14348907 * j) := by
  intro j ha hb
  by_cases c0 : j < 49000
  · exact block_safe ⟨21, by norm_num⟩ blockF_48000 j (by omega) (by omega)
  by_cases c1 : j < 50000
  · exact block_safe ⟨21, by norm_num⟩ blockF_49000 j (by omega) (by omega)
  by_cases c2 : j < 51000
  · exact block_safe ⟨21, by norm_num⟩ blockF_50000 j (by omega) (by omega)
  by_cases c3 : j < 52000
  · exact block_safe ⟨21, by norm_num⟩ blockF_51000 j (by omega) (by omega)
  by_cases c4 : j < 53000
  · exact block_safe ⟨21, by norm_num⟩ blockF_52000 j (by omega) (by omega)
  by_cases c5 : j < 54000
  · exact block_safe ⟨21, by norm_num⟩ blockF_53000 j (by omega) (by omega)
  by_cases c6 : j < 55000
  · exact block_safe ⟨21, by norm_num⟩ blockF_54000 j (by omega) (by omega)
  by_cases c7 : j < 56000
  · exact block_safe ⟨21, by norm_num⟩ blockF_55000 j (by omega) (by omega)
  exact block_safe ⟨21, by norm_num⟩ blockF_56000 j (by omega) (by omega)

#print axioms batchF

end CollatzConjecture.DyadicMixedCensus
