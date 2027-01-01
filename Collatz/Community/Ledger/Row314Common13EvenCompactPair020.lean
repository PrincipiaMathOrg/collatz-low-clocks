import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData040
import Collatz.Community.Ledger.Row314Common13EvenData041

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P040
open Row314Common13EvenData (page040 facts040)

private theorem block0 : block page040 0 32 = true := by decide +kernel
private theorem block1 : block page040 32 32 = true := by decide +kernel
private theorem block2 : block page040 64 32 = true := by decide +kernel
private theorem block3 : block page040 96 32 = true := by decide +kernel
private theorem block4 : block page040 128 32 = true := by decide +kernel
private theorem block5 : block page040 160 32 = true := by decide +kernel
private theorem block6 : block page040 192 32 = true := by decide +kernel
private theorem block7 : block page040 224 32 = true := by decide +kernel

theorem all_prices : page040.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts040.1 ▸ hi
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
end P040

namespace P041
open Row314Common13EvenData (page041 facts041)

private theorem block0 : block page041 0 32 = true := by decide +kernel
private theorem block1 : block page041 32 32 = true := by decide +kernel
private theorem block2 : block page041 64 32 = true := by decide +kernel
private theorem block3 : block page041 96 32 = true := by decide +kernel
private theorem block4 : block page041 128 32 = true := by decide +kernel
private theorem block5 : block page041 160 32 = true := by decide +kernel
private theorem block6 : block page041 192 32 = true := by decide +kernel
private theorem block7 : block page041 224 32 = true := by decide +kernel

theorem all_prices : page041.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts041.1 ▸ hi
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
end P041

end CollatzConjecture.Row314Common13EvenCompactPrices
