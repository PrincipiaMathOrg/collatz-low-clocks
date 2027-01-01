import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData016
import Collatz.Community.Ledger.Row314Common13EvenData017

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P016
open Row314Common13EvenData (page016 facts016)

private theorem block0 : block page016 0 32 = true := by decide +kernel
private theorem block1 : block page016 32 32 = true := by decide +kernel
private theorem block2 : block page016 64 32 = true := by decide +kernel
private theorem block3 : block page016 96 32 = true := by decide +kernel
private theorem block4 : block page016 128 32 = true := by decide +kernel
private theorem block5 : block page016 160 32 = true := by decide +kernel
private theorem block6 : block page016 192 32 = true := by decide +kernel
private theorem block7 : block page016 224 32 = true := by decide +kernel

theorem all_prices : page016.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts016.1 ▸ hi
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
end P016

namespace P017
open Row314Common13EvenData (page017 facts017)

private theorem block0 : block page017 0 32 = true := by decide +kernel
private theorem block1 : block page017 32 32 = true := by decide +kernel
private theorem block2 : block page017 64 32 = true := by decide +kernel
private theorem block3 : block page017 96 32 = true := by decide +kernel
private theorem block4 : block page017 128 32 = true := by decide +kernel
private theorem block5 : block page017 160 32 = true := by decide +kernel
private theorem block6 : block page017 192 32 = true := by decide +kernel
private theorem block7 : block page017 224 32 = true := by decide +kernel

theorem all_prices : page017.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts017.1 ▸ hi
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
end P017

end CollatzConjecture.Row314Common13EvenCompactPrices
