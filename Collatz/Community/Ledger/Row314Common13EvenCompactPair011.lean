import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData022
import Collatz.Community.Ledger.Row314Common13EvenData023

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P022
open Row314Common13EvenData (page022 facts022)

private theorem block0 : block page022 0 32 = true := by decide +kernel
private theorem block1 : block page022 32 32 = true := by decide +kernel
private theorem block2 : block page022 64 32 = true := by decide +kernel
private theorem block3 : block page022 96 32 = true := by decide +kernel
private theorem block4 : block page022 128 32 = true := by decide +kernel
private theorem block5 : block page022 160 32 = true := by decide +kernel
private theorem block6 : block page022 192 32 = true := by decide +kernel
private theorem block7 : block page022 224 32 = true := by decide +kernel

theorem all_prices : page022.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts022.1 ▸ hi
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
end P022

namespace P023
open Row314Common13EvenData (page023 facts023)

private theorem block0 : block page023 0 32 = true := by decide +kernel
private theorem block1 : block page023 32 32 = true := by decide +kernel
private theorem block2 : block page023 64 32 = true := by decide +kernel
private theorem block3 : block page023 96 32 = true := by decide +kernel
private theorem block4 : block page023 128 32 = true := by decide +kernel
private theorem block5 : block page023 160 32 = true := by decide +kernel
private theorem block6 : block page023 192 32 = true := by decide +kernel
private theorem block7 : block page023 224 32 = true := by decide +kernel

theorem all_prices : page023.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts023.1 ▸ hi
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
end P023

end CollatzConjecture.Row314Common13EvenCompactPrices
