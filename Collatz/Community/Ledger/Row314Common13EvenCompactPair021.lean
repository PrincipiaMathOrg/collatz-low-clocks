import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData042
import Collatz.Community.Ledger.Row314Common13EvenData043

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P042
open Row314Common13EvenData (page042 facts042)

private theorem block0 : block page042 0 32 = true := by decide +kernel
private theorem block1 : block page042 32 32 = true := by decide +kernel
private theorem block2 : block page042 64 32 = true := by decide +kernel
private theorem block3 : block page042 96 32 = true := by decide +kernel
private theorem block4 : block page042 128 32 = true := by decide +kernel
private theorem block5 : block page042 160 32 = true := by decide +kernel
private theorem block6 : block page042 192 32 = true := by decide +kernel
private theorem block7 : block page042 224 32 = true := by decide +kernel

theorem all_prices : page042.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts042.1 ▸ hi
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
end P042

namespace P043
open Row314Common13EvenData (page043 facts043)

private theorem block0 : block page043 0 32 = true := by decide +kernel
private theorem block1 : block page043 32 32 = true := by decide +kernel
private theorem block2 : block page043 64 32 = true := by decide +kernel
private theorem block3 : block page043 96 32 = true := by decide +kernel
private theorem block4 : block page043 128 32 = true := by decide +kernel
private theorem block5 : block page043 160 32 = true := by decide +kernel
private theorem block6 : block page043 192 32 = true := by decide +kernel
private theorem block7 : block page043 224 32 = true := by decide +kernel

theorem all_prices : page043.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts043.1 ▸ hi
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
end P043

end CollatzConjecture.Row314Common13EvenCompactPrices
