import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData010
import Collatz.Community.Ledger.Row314Common13EvenData011

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P010
open Row314Common13EvenData (page010 facts010)

private theorem block0 : block page010 0 32 = true := by decide +kernel
private theorem block1 : block page010 32 32 = true := by decide +kernel
private theorem block2 : block page010 64 32 = true := by decide +kernel
private theorem block3 : block page010 96 32 = true := by decide +kernel
private theorem block4 : block page010 128 32 = true := by decide +kernel
private theorem block5 : block page010 160 32 = true := by decide +kernel
private theorem block6 : block page010 192 32 = true := by decide +kernel
private theorem block7 : block page010 224 32 = true := by decide +kernel

theorem all_prices : page010.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts010.1 ▸ hi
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
end P010

namespace P011
open Row314Common13EvenData (page011 facts011)

private theorem block0 : block page011 0 32 = true := by decide +kernel
private theorem block1 : block page011 32 32 = true := by decide +kernel
private theorem block2 : block page011 64 32 = true := by decide +kernel
private theorem block3 : block page011 96 32 = true := by decide +kernel
private theorem block4 : block page011 128 32 = true := by decide +kernel
private theorem block5 : block page011 160 32 = true := by decide +kernel
private theorem block6 : block page011 192 32 = true := by decide +kernel
private theorem block7 : block page011 224 32 = true := by decide +kernel

theorem all_prices : page011.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts011.1 ▸ hi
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
end P011

end CollatzConjecture.Row314Common13EvenCompactPrices
