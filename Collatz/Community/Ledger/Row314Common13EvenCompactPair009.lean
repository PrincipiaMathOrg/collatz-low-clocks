import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData018
import Collatz.Community.Ledger.Row314Common13EvenData019

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P018
open Row314Common13EvenData (page018 facts018)

private theorem block0 : block page018 0 32 = true := by decide +kernel
private theorem block1 : block page018 32 32 = true := by decide +kernel
private theorem block2 : block page018 64 32 = true := by decide +kernel
private theorem block3 : block page018 96 32 = true := by decide +kernel
private theorem block4 : block page018 128 32 = true := by decide +kernel
private theorem block5 : block page018 160 32 = true := by decide +kernel
private theorem block6 : block page018 192 32 = true := by decide +kernel
private theorem block7 : block page018 224 32 = true := by decide +kernel

theorem all_prices : page018.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts018.1 ▸ hi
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
end P018

namespace P019
open Row314Common13EvenData (page019 facts019)

private theorem block0 : block page019 0 32 = true := by decide +kernel
private theorem block1 : block page019 32 32 = true := by decide +kernel
private theorem block2 : block page019 64 32 = true := by decide +kernel
private theorem block3 : block page019 96 32 = true := by decide +kernel
private theorem block4 : block page019 128 32 = true := by decide +kernel
private theorem block5 : block page019 160 32 = true := by decide +kernel
private theorem block6 : block page019 192 32 = true := by decide +kernel
private theorem block7 : block page019 224 32 = true := by decide +kernel

theorem all_prices : page019.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts019.1 ▸ hi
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
end P019

end CollatzConjecture.Row314Common13EvenCompactPrices
