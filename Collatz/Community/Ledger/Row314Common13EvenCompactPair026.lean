import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData052
import Collatz.Community.Ledger.Row314Common13EvenData053

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P052
open Row314Common13EvenData (page052 facts052)

private theorem block0 : block page052 0 32 = true := by decide +kernel
private theorem block1 : block page052 32 32 = true := by decide +kernel
private theorem block2 : block page052 64 32 = true := by decide +kernel
private theorem block3 : block page052 96 32 = true := by decide +kernel
private theorem block4 : block page052 128 32 = true := by decide +kernel
private theorem block5 : block page052 160 32 = true := by decide +kernel
private theorem block6 : block page052 192 32 = true := by decide +kernel
private theorem block7 : block page052 224 32 = true := by decide +kernel

theorem all_prices : page052.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts052.1 ▸ hi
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
end P052

namespace P053
open Row314Common13EvenData (page053 facts053)

private theorem block0 : block page053 0 32 = true := by decide +kernel
private theorem block1 : block page053 32 32 = true := by decide +kernel
private theorem block2 : block page053 64 32 = true := by decide +kernel
private theorem block3 : block page053 96 32 = true := by decide +kernel
private theorem block4 : block page053 128 32 = true := by decide +kernel
private theorem block5 : block page053 160 32 = true := by decide +kernel
private theorem block6 : block page053 192 32 = true := by decide +kernel
private theorem block7 : block page053 224 32 = true := by decide +kernel

theorem all_prices : page053.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts053.1 ▸ hi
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
end P053

end CollatzConjecture.Row314Common13EvenCompactPrices
