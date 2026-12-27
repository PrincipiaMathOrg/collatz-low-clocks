import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData046
import Collatz.Community.Ledger.Row314Common13EvenData047

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P046
open Row314Common13EvenData (page046 facts046)

private theorem block0 : block page046 0 32 = true := by decide +kernel
private theorem block1 : block page046 32 32 = true := by decide +kernel
private theorem block2 : block page046 64 32 = true := by decide +kernel
private theorem block3 : block page046 96 32 = true := by decide +kernel
private theorem block4 : block page046 128 32 = true := by decide +kernel
private theorem block5 : block page046 160 32 = true := by decide +kernel
private theorem block6 : block page046 192 32 = true := by decide +kernel
private theorem block7 : block page046 224 32 = true := by decide +kernel

theorem all_prices : page046.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts046.1 ▸ hi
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
end P046

namespace P047
open Row314Common13EvenData (page047 facts047)

private theorem block0 : block page047 0 32 = true := by decide +kernel
private theorem block1 : block page047 32 32 = true := by decide +kernel
private theorem block2 : block page047 64 32 = true := by decide +kernel
private theorem block3 : block page047 96 32 = true := by decide +kernel
private theorem block4 : block page047 128 32 = true := by decide +kernel
private theorem block5 : block page047 160 32 = true := by decide +kernel
private theorem block6 : block page047 192 32 = true := by decide +kernel
private theorem block7 : block page047 224 32 = true := by decide +kernel

theorem all_prices : page047.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts047.1 ▸ hi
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
end P047

end CollatzConjecture.Row314Common13EvenCompactPrices
