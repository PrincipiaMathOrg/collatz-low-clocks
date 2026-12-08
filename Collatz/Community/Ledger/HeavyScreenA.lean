import Collatz.Community.Ledger.TwentyOneHeavyMinima

namespace CollatzConjecture.HeavyPrefixCheck
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000000
attribute [local irreducible] fast screen

theorem c00 : screen 158 3 36 true 1125002 9 7676249=true := by rw [←fast_eq]; decide +kernel
theorem c0100 : screen 156 3 36 true 281252 9 1919062=true := by rw [←fast_eq]; decide +kernel
theorem c0101 : screen 156 3 37 false 93752 3 1919061=true := by rw [←fast_eq]; decide +kernel
theorem c011 : screen 157 3 36 true 562508 9 3838124=true := by rw [←fast_eq]; decide +kernel
theorem c10000 : screen 155 3 35 true 421877 27 959531=true := by rw [←fast_eq]; decide +kernel
theorem c10001 : screen 155 3 36 false 140630 9 959530=true := by rw [←fast_eq]; decide +kernel
theorem c1001 : screen 156 3 35 true 843767 27 1919061=true := by rw [←fast_eq]; decide +kernel
theorem c101 : screen 157 3 35 true 1687520 27 3838124=true := by rw [←fast_eq]; decide +kernel

end CollatzConjecture.HeavyPrefixCheck
