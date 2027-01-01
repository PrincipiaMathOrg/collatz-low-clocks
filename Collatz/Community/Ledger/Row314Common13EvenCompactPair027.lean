import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData054
import Collatz.Community.Ledger.Row314Common13EvenData055

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P054
open Row314Common13EvenData (page054 facts054)

private theorem block0 : block page054 0 32 = true := by decide +kernel
private theorem block1 : block page054 32 32 = true := by decide +kernel
private theorem block2 : block page054 64 32 = true := by decide +kernel
private theorem block3 : block page054 96 32 = true := by decide +kernel
private theorem block4 : block page054 128 32 = true := by decide +kernel
private theorem block5 : block page054 160 32 = true := by decide +kernel
private theorem block6 : block page054 192 32 = true := by decide +kernel
private theorem block7 : block page054 224 32 = true := by decide +kernel

theorem all_prices : page054.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts054.1 ▸ hi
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
end P054

namespace P055
open Row314Common13EvenData (page055 facts055)

private theorem block0 : block page055 0 32 = true := by decide +kernel
private theorem block1 : block page055 32 32 = true := by decide +kernel
private theorem block2 : block page055 64 32 = true := by decide +kernel
private theorem block3 : block page055 96 32 = true := by decide +kernel
private theorem block4 : block page055 128 32 = true := by decide +kernel
private theorem block5 : block page055 160 32 = true := by decide +kernel
private theorem block6 : block page055 192 32 = true := by decide +kernel
private theorem block7 : block page055 224 32 = true := by decide +kernel

theorem all_prices : page055.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts055.1 ▸ hi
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
end P055

end CollatzConjecture.Row314Common13EvenCompactPrices
