import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData000
import Collatz.Community.Ledger.Row314Common13EvenData001

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P000
open Row314Common13EvenData (page000 facts000)

private theorem block0 : block page000 0 32 = true := by decide +kernel
private theorem block1 : block page000 32 32 = true := by decide +kernel
private theorem block2 : block page000 64 32 = true := by decide +kernel
private theorem block3 : block page000 96 32 = true := by decide +kernel
private theorem block4 : block page000 128 32 = true := by decide +kernel
private theorem block5 : block page000 160 32 = true := by decide +kernel
private theorem block6 : block page000 192 32 = true := by decide +kernel
private theorem block7 : block page000 224 32 = true := by decide +kernel

theorem all_prices : page000.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts000.1 ▸ hi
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
end P000

namespace P001
open Row314Common13EvenData (page001 facts001)

private theorem block0 : block page001 0 32 = true := by decide +kernel
private theorem block1 : block page001 32 32 = true := by decide +kernel
private theorem block2 : block page001 64 32 = true := by decide +kernel
private theorem block3 : block page001 96 32 = true := by decide +kernel
private theorem block4 : block page001 128 32 = true := by decide +kernel
private theorem block5 : block page001 160 32 = true := by decide +kernel
private theorem block6 : block page001 192 32 = true := by decide +kernel
private theorem block7 : block page001 224 32 = true := by decide +kernel

theorem all_prices : page001.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts001.1 ▸ hi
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
end P001

end CollatzConjecture.Row314Common13EvenCompactPrices
