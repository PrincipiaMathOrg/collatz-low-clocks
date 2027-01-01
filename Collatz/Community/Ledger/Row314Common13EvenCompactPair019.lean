import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData038
import Collatz.Community.Ledger.Row314Common13EvenData039

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P038
open Row314Common13EvenData (page038 facts038)

private theorem block0 : block page038 0 32 = true := by decide +kernel
private theorem block1 : block page038 32 32 = true := by decide +kernel
private theorem block2 : block page038 64 32 = true := by decide +kernel
private theorem block3 : block page038 96 32 = true := by decide +kernel
private theorem block4 : block page038 128 32 = true := by decide +kernel
private theorem block5 : block page038 160 32 = true := by decide +kernel
private theorem block6 : block page038 192 32 = true := by decide +kernel
private theorem block7 : block page038 224 32 = true := by decide +kernel

theorem all_prices : page038.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts038.1 ▸ hi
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
end P038

namespace P039
open Row314Common13EvenData (page039 facts039)

private theorem block0 : block page039 0 32 = true := by decide +kernel
private theorem block1 : block page039 32 32 = true := by decide +kernel
private theorem block2 : block page039 64 32 = true := by decide +kernel
private theorem block3 : block page039 96 32 = true := by decide +kernel
private theorem block4 : block page039 128 32 = true := by decide +kernel
private theorem block5 : block page039 160 32 = true := by decide +kernel
private theorem block6 : block page039 192 32 = true := by decide +kernel
private theorem block7 : block page039 224 32 = true := by decide +kernel

theorem all_prices : page039.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts039.1 ▸ hi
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
end P039

end CollatzConjecture.Row314Common13EvenCompactPrices
