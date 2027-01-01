import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData006
import Collatz.Community.Ledger.Row314Common13EvenData007

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P006
open Row314Common13EvenData (page006 facts006)

private theorem block0 : block page006 0 32 = true := by decide +kernel
private theorem block1 : block page006 32 32 = true := by decide +kernel
private theorem block2 : block page006 64 32 = true := by decide +kernel
private theorem block3 : block page006 96 32 = true := by decide +kernel
private theorem block4 : block page006 128 32 = true := by decide +kernel
private theorem block5 : block page006 160 32 = true := by decide +kernel
private theorem block6 : block page006 192 32 = true := by decide +kernel
private theorem block7 : block page006 224 32 = true := by decide +kernel

theorem all_prices : page006.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts006.1 ▸ hi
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
end P006

namespace P007
open Row314Common13EvenData (page007 facts007)

private theorem block0 : block page007 0 32 = true := by decide +kernel
private theorem block1 : block page007 32 32 = true := by decide +kernel
private theorem block2 : block page007 64 32 = true := by decide +kernel
private theorem block3 : block page007 96 32 = true := by decide +kernel
private theorem block4 : block page007 128 32 = true := by decide +kernel
private theorem block5 : block page007 160 32 = true := by decide +kernel
private theorem block6 : block page007 192 32 = true := by decide +kernel
private theorem block7 : block page007 224 32 = true := by decide +kernel

theorem all_prices : page007.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts007.1 ▸ hi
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
end P007

end CollatzConjecture.Row314Common13EvenCompactPrices
