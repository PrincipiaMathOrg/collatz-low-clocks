import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData030
import Collatz.Community.Ledger.Row314Common13EvenData031

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P030
open Row314Common13EvenData (page030 facts030)

private theorem block0 : block page030 0 32 = true := by decide +kernel
private theorem block1 : block page030 32 32 = true := by decide +kernel
private theorem block2 : block page030 64 32 = true := by decide +kernel
private theorem block3 : block page030 96 32 = true := by decide +kernel
private theorem block4 : block page030 128 32 = true := by decide +kernel
private theorem block5 : block page030 160 32 = true := by decide +kernel
private theorem block6 : block page030 192 32 = true := by decide +kernel
private theorem block7 : block page030 224 32 = true := by decide +kernel

theorem all_prices : page030.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts030.1 ▸ hi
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
end P030

namespace P031
open Row314Common13EvenData (page031 facts031)

private theorem block0 : block page031 0 32 = true := by decide +kernel
private theorem block1 : block page031 32 32 = true := by decide +kernel
private theorem block2 : block page031 64 32 = true := by decide +kernel
private theorem block3 : block page031 96 32 = true := by decide +kernel
private theorem block4 : block page031 128 32 = true := by decide +kernel
private theorem block5 : block page031 160 32 = true := by decide +kernel
private theorem block6 : block page031 192 32 = true := by decide +kernel
private theorem block7 : block page031 224 32 = true := by decide +kernel

theorem all_prices : page031.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts031.1 ▸ hi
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
end P031

end CollatzConjecture.Row314Common13EvenCompactPrices
