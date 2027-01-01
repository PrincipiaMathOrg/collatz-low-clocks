import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData028
import Collatz.Community.Ledger.Row314Common13EvenData029

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P028
open Row314Common13EvenData (page028 facts028)

private theorem block0 : block page028 0 32 = true := by decide +kernel
private theorem block1 : block page028 32 32 = true := by decide +kernel
private theorem block2 : block page028 64 32 = true := by decide +kernel
private theorem block3 : block page028 96 32 = true := by decide +kernel
private theorem block4 : block page028 128 32 = true := by decide +kernel
private theorem block5 : block page028 160 32 = true := by decide +kernel
private theorem block6 : block page028 192 32 = true := by decide +kernel
private theorem block7 : block page028 224 32 = true := by decide +kernel

theorem all_prices : page028.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts028.1 ▸ hi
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
end P028

namespace P029
open Row314Common13EvenData (page029 facts029)

private theorem block0 : block page029 0 32 = true := by decide +kernel
private theorem block1 : block page029 32 32 = true := by decide +kernel
private theorem block2 : block page029 64 32 = true := by decide +kernel
private theorem block3 : block page029 96 32 = true := by decide +kernel
private theorem block4 : block page029 128 32 = true := by decide +kernel
private theorem block5 : block page029 160 32 = true := by decide +kernel
private theorem block6 : block page029 192 32 = true := by decide +kernel
private theorem block7 : block page029 224 32 = true := by decide +kernel

theorem all_prices : page029.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts029.1 ▸ hi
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
end P029

end CollatzConjecture.Row314Common13EvenCompactPrices
