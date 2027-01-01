import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData050
import Collatz.Community.Ledger.Row314Common13EvenData051

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P050
open Row314Common13EvenData (page050 facts050)

private theorem block0 : block page050 0 32 = true := by decide +kernel
private theorem block1 : block page050 32 32 = true := by decide +kernel
private theorem block2 : block page050 64 32 = true := by decide +kernel
private theorem block3 : block page050 96 32 = true := by decide +kernel
private theorem block4 : block page050 128 32 = true := by decide +kernel
private theorem block5 : block page050 160 32 = true := by decide +kernel
private theorem block6 : block page050 192 32 = true := by decide +kernel
private theorem block7 : block page050 224 32 = true := by decide +kernel

theorem all_prices : page050.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts050.1 ▸ hi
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
end P050

namespace P051
open Row314Common13EvenData (page051 facts051)

private theorem block0 : block page051 0 32 = true := by decide +kernel
private theorem block1 : block page051 32 32 = true := by decide +kernel
private theorem block2 : block page051 64 32 = true := by decide +kernel
private theorem block3 : block page051 96 32 = true := by decide +kernel
private theorem block4 : block page051 128 32 = true := by decide +kernel
private theorem block5 : block page051 160 32 = true := by decide +kernel
private theorem block6 : block page051 192 32 = true := by decide +kernel
private theorem block7 : block page051 224 32 = true := by decide +kernel

theorem all_prices : page051.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts051.1 ▸ hi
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
end P051

end CollatzConjecture.Row314Common13EvenCompactPrices
