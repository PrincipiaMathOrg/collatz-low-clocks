import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData034
import Collatz.Community.Ledger.Row314Common13EvenData035

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P034
open Row314Common13EvenData (page034 facts034)

private theorem block0 : block page034 0 32 = true := by decide +kernel
private theorem block1 : block page034 32 32 = true := by decide +kernel
private theorem block2 : block page034 64 32 = true := by decide +kernel
private theorem block3 : block page034 96 32 = true := by decide +kernel
private theorem block4 : block page034 128 32 = true := by decide +kernel
private theorem block5 : block page034 160 32 = true := by decide +kernel
private theorem block6 : block page034 192 32 = true := by decide +kernel
private theorem block7 : block page034 224 32 = true := by decide +kernel

theorem all_prices : page034.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts034.1 ▸ hi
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
end P034

namespace P035
open Row314Common13EvenData (page035 facts035)

private theorem block0 : block page035 0 32 = true := by decide +kernel
private theorem block1 : block page035 32 32 = true := by decide +kernel
private theorem block2 : block page035 64 32 = true := by decide +kernel
private theorem block3 : block page035 96 32 = true := by decide +kernel
private theorem block4 : block page035 128 32 = true := by decide +kernel
private theorem block5 : block page035 160 32 = true := by decide +kernel
private theorem block6 : block page035 192 32 = true := by decide +kernel
private theorem block7 : block page035 224 32 = true := by decide +kernel

theorem all_prices : page035.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts035.1 ▸ hi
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
end P035

end CollatzConjecture.Row314Common13EvenCompactPrices
