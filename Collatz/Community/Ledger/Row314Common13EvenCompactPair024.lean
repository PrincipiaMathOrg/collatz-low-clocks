import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData048
import Collatz.Community.Ledger.Row314Common13EvenData049

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P048
open Row314Common13EvenData (page048 facts048)

private theorem block0 : block page048 0 32 = true := by decide +kernel
private theorem block1 : block page048 32 32 = true := by decide +kernel
private theorem block2 : block page048 64 32 = true := by decide +kernel
private theorem block3 : block page048 96 32 = true := by decide +kernel
private theorem block4 : block page048 128 32 = true := by decide +kernel
private theorem block5 : block page048 160 32 = true := by decide +kernel
private theorem block6 : block page048 192 32 = true := by decide +kernel
private theorem block7 : block page048 224 32 = true := by decide +kernel

theorem all_prices : page048.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts048.1 ▸ hi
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
end P048

namespace P049
open Row314Common13EvenData (page049 facts049)

private theorem block0 : block page049 0 32 = true := by decide +kernel
private theorem block1 : block page049 32 32 = true := by decide +kernel
private theorem block2 : block page049 64 32 = true := by decide +kernel
private theorem block3 : block page049 96 32 = true := by decide +kernel
private theorem block4 : block page049 128 32 = true := by decide +kernel
private theorem block5 : block page049 160 32 = true := by decide +kernel
private theorem block6 : block page049 192 32 = true := by decide +kernel
private theorem block7 : block page049 224 32 = true := by decide +kernel

theorem all_prices : page049.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts049.1 ▸ hi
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
end P049

end CollatzConjecture.Row314Common13EvenCompactPrices
