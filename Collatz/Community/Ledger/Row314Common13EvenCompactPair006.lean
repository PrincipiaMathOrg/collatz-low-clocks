import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData012
import Collatz.Community.Ledger.Row314Common13EvenData013

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P012
open Row314Common13EvenData (page012 facts012)

private theorem block0 : block page012 0 32 = true := by decide +kernel
private theorem block1 : block page012 32 32 = true := by decide +kernel
private theorem block2 : block page012 64 32 = true := by decide +kernel
private theorem block3 : block page012 96 32 = true := by decide +kernel
private theorem block4 : block page012 128 32 = true := by decide +kernel
private theorem block5 : block page012 160 32 = true := by decide +kernel
private theorem block6 : block page012 192 32 = true := by decide +kernel
private theorem block7 : block page012 224 32 = true := by decide +kernel

theorem all_prices : page012.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts012.1 ▸ hi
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
end P012

namespace P013
open Row314Common13EvenData (page013 facts013)

private theorem block0 : block page013 0 32 = true := by decide +kernel
private theorem block1 : block page013 32 32 = true := by decide +kernel
private theorem block2 : block page013 64 32 = true := by decide +kernel
private theorem block3 : block page013 96 32 = true := by decide +kernel
private theorem block4 : block page013 128 32 = true := by decide +kernel
private theorem block5 : block page013 160 32 = true := by decide +kernel
private theorem block6 : block page013 192 32 = true := by decide +kernel
private theorem block7 : block page013 224 32 = true := by decide +kernel

theorem all_prices : page013.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts013.1 ▸ hi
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
end P013

end CollatzConjecture.Row314Common13EvenCompactPrices
