import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData002
import Collatz.Community.Ledger.Row314Common13EvenData003

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P002
open Row314Common13EvenData (page002 facts002)

private theorem block0 : block page002 0 32 = true := by decide +kernel
private theorem block1 : block page002 32 32 = true := by decide +kernel
private theorem block2 : block page002 64 32 = true := by decide +kernel
private theorem block3 : block page002 96 32 = true := by decide +kernel
private theorem block4 : block page002 128 32 = true := by decide +kernel
private theorem block5 : block page002 160 32 = true := by decide +kernel
private theorem block6 : block page002 192 32 = true := by decide +kernel
private theorem block7 : block page002 224 32 = true := by decide +kernel

theorem all_prices : page002.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts002.1 ▸ hi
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
end P002

namespace P003
open Row314Common13EvenData (page003 facts003)

private theorem block0 : block page003 0 32 = true := by decide +kernel
private theorem block1 : block page003 32 32 = true := by decide +kernel
private theorem block2 : block page003 64 32 = true := by decide +kernel
private theorem block3 : block page003 96 32 = true := by decide +kernel
private theorem block4 : block page003 128 32 = true := by decide +kernel
private theorem block5 : block page003 160 32 = true := by decide +kernel
private theorem block6 : block page003 192 32 = true := by decide +kernel
private theorem block7 : block page003 224 32 = true := by decide +kernel

theorem all_prices : page003.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts003.1 ▸ hi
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
end P003

end CollatzConjecture.Row314Common13EvenCompactPrices
