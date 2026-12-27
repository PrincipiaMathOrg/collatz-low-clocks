import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData004
import Collatz.Community.Ledger.Row314Common13EvenData005

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P004
open Row314Common13EvenData (page004 facts004)

private theorem block0 : block page004 0 32 = true := by decide +kernel
private theorem block1 : block page004 32 32 = true := by decide +kernel
private theorem block2 : block page004 64 32 = true := by decide +kernel
private theorem block3 : block page004 96 32 = true := by decide +kernel
private theorem block4 : block page004 128 32 = true := by decide +kernel
private theorem block5 : block page004 160 32 = true := by decide +kernel
private theorem block6 : block page004 192 32 = true := by decide +kernel
private theorem block7 : block page004 224 32 = true := by decide +kernel

theorem all_prices : page004.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts004.1 ▸ hi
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
end P004

namespace P005
open Row314Common13EvenData (page005 facts005)

private theorem block0 : block page005 0 32 = true := by decide +kernel
private theorem block1 : block page005 32 32 = true := by decide +kernel
private theorem block2 : block page005 64 32 = true := by decide +kernel
private theorem block3 : block page005 96 32 = true := by decide +kernel
private theorem block4 : block page005 128 32 = true := by decide +kernel
private theorem block5 : block page005 160 32 = true := by decide +kernel
private theorem block6 : block page005 192 32 = true := by decide +kernel
private theorem block7 : block page005 224 32 = true := by decide +kernel

theorem all_prices : page005.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts005.1 ▸ hi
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
end P005

end CollatzConjecture.Row314Common13EvenCompactPrices
