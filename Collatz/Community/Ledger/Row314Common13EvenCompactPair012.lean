import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData024
import Collatz.Community.Ledger.Row314Common13EvenData025

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P024
open Row314Common13EvenData (page024 facts024)

private theorem block0 : block page024 0 32 = true := by decide +kernel
private theorem block1 : block page024 32 32 = true := by decide +kernel
private theorem block2 : block page024 64 32 = true := by decide +kernel
private theorem block3 : block page024 96 32 = true := by decide +kernel
private theorem block4 : block page024 128 32 = true := by decide +kernel
private theorem block5 : block page024 160 32 = true := by decide +kernel
private theorem block6 : block page024 192 32 = true := by decide +kernel
private theorem block7 : block page024 224 32 = true := by decide +kernel

theorem all_prices : page024.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts024.1 ▸ hi
  by_cases h0 : i < 32
  · exact of_block block0 hi (by omega) (by omega)
  by_cases h1 : i < 64
  · exact of_block block1 hi (by omega) (by omega)
  by_cases h2 : i < 96
  · exact of_block block2 hi (by omega) (by omega)
  by_cases h3 : i < 128
  · exact of_block block3 hi (by omega) (by omega)
  by_cases h4 : i < 160
  · exact of_block block4 hi (by omega) (by omega)
  by_cases h5 : i < 192
  · exact of_block block5 hi (by omega) (by omega)
  by_cases h6 : i < 224
  · exact of_block block6 hi (by omega) (by omega)
  exact of_block block7 hi (by omega) (by omega)

#print axioms all_prices
end P024

namespace P025
open Row314Common13EvenData (page025 facts025)

private theorem block0 : block page025 0 32 = true := by decide +kernel
private theorem block1 : block page025 32 32 = true := by decide +kernel
private theorem block2 : block page025 64 32 = true := by decide +kernel
private theorem block3 : block page025 96 32 = true := by decide +kernel
private theorem block4 : block page025 128 32 = true := by decide +kernel
private theorem block5 : block page025 160 32 = true := by decide +kernel
private theorem block6 : block page025 192 32 = true := by decide +kernel
private theorem block7 : block page025 224 32 = true := by decide +kernel

theorem all_prices : page025.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts025.1 ▸ hi
  by_cases h0 : i < 32
  · exact of_block block0 hi (by omega) (by omega)
  by_cases h1 : i < 64
  · exact of_block block1 hi (by omega) (by omega)
  by_cases h2 : i < 96
  · exact of_block block2 hi (by omega) (by omega)
  by_cases h3 : i < 128
  · exact of_block block3 hi (by omega) (by omega)
  by_cases h4 : i < 160
  · exact of_block block4 hi (by omega) (by omega)
  by_cases h5 : i < 192
  · exact of_block block5 hi (by omega) (by omega)
  by_cases h6 : i < 224
  · exact of_block block6 hi (by omega) (by omega)
  exact of_block block7 hi (by omega) (by omega)

#print axioms all_prices
end P025

end CollatzConjecture.Row314Common13EvenCompactPrices
