import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData060
import Collatz.Community.Ledger.Row314Common13EvenData061

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P060
open Row314Common13EvenData (page060 facts060)

private theorem block0 : block page060 0 32 = true := by decide +kernel
private theorem block1 : block page060 32 32 = true := by decide +kernel
private theorem block2 : block page060 64 32 = true := by decide +kernel
private theorem block3 : block page060 96 32 = true := by decide +kernel
private theorem block4 : block page060 128 32 = true := by decide +kernel
private theorem block5 : block page060 160 32 = true := by decide +kernel
private theorem block6 : block page060 192 32 = true := by decide +kernel
private theorem block7 : block page060 224 32 = true := by decide +kernel

theorem all_prices : page060.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts060.1 ▸ hi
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
end P060

namespace P061
open Row314Common13EvenData (page061 facts061)

private theorem block0 : block page061 0 26 = true := by decide +kernel

theorem all_prices : page061.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 26 := facts061.1 ▸ hi
  exact of_block block0 hi (by omega) bound

#print axioms all_prices
end P061

end CollatzConjecture.Row314Common13EvenCompactPrices
