import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData032
import Collatz.Community.Ledger.Row314Common13EvenData033

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P032
open Row314Common13EvenData (page032 facts032)

private theorem block0 : block page032 0 32 = true := by decide +kernel
private theorem block1 : block page032 32 32 = true := by decide +kernel
private theorem block2 : block page032 64 32 = true := by decide +kernel
private theorem block3 : block page032 96 32 = true := by decide +kernel
private theorem block4 : block page032 128 32 = true := by decide +kernel
private theorem block5 : block page032 160 32 = true := by decide +kernel
private theorem block6 : block page032 192 32 = true := by decide +kernel
private theorem block7 : block page032 224 32 = true := by decide +kernel

theorem all_prices : page032.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts032.1 ▸ hi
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
end P032

namespace P033
open Row314Common13EvenData (page033 facts033)

private theorem block0 : block page033 0 32 = true := by decide +kernel
private theorem block1 : block page033 32 32 = true := by decide +kernel
private theorem block2 : block page033 64 32 = true := by decide +kernel
private theorem block3 : block page033 96 32 = true := by decide +kernel
private theorem block4 : block page033 128 32 = true := by decide +kernel
private theorem block5 : block page033 160 32 = true := by decide +kernel
private theorem block6 : block page033 192 32 = true := by decide +kernel
private theorem block7 : block page033 224 32 = true := by decide +kernel

theorem all_prices : page033.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts033.1 ▸ hi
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
end P033

end CollatzConjecture.Row314Common13EvenCompactPrices
