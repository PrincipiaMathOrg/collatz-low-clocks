import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData008
import Collatz.Community.Ledger.Row314Common13EvenData009

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P008
open Row314Common13EvenData (page008 facts008)

private theorem block0 : block page008 0 32 = true := by decide +kernel
private theorem block1 : block page008 32 32 = true := by decide +kernel
private theorem block2 : block page008 64 32 = true := by decide +kernel
private theorem block3 : block page008 96 32 = true := by decide +kernel
private theorem block4 : block page008 128 32 = true := by decide +kernel
private theorem block5 : block page008 160 32 = true := by decide +kernel
private theorem block6 : block page008 192 32 = true := by decide +kernel
private theorem block7 : block page008 224 32 = true := by decide +kernel

theorem all_prices : page008.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts008.1 ▸ hi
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
end P008

namespace P009
open Row314Common13EvenData (page009 facts009)

private theorem block0 : block page009 0 32 = true := by decide +kernel
private theorem block1 : block page009 32 32 = true := by decide +kernel
private theorem block2 : block page009 64 32 = true := by decide +kernel
private theorem block3 : block page009 96 32 = true := by decide +kernel
private theorem block4 : block page009 128 32 = true := by decide +kernel
private theorem block5 : block page009 160 32 = true := by decide +kernel
private theorem block6 : block page009 192 32 = true := by decide +kernel
private theorem block7 : block page009 224 32 = true := by decide +kernel

theorem all_prices : page009.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts009.1 ▸ hi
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
end P009

end CollatzConjecture.Row314Common13EvenCompactPrices
