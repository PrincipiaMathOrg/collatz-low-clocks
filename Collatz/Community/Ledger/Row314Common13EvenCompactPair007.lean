import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData014
import Collatz.Community.Ledger.Row314Common13EvenData015

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P014
open Row314Common13EvenData (page014 facts014)

private theorem block0 : block page014 0 32 = true := by decide +kernel
private theorem block1 : block page014 32 32 = true := by decide +kernel
private theorem block2 : block page014 64 32 = true := by decide +kernel
private theorem block3 : block page014 96 32 = true := by decide +kernel
private theorem block4 : block page014 128 32 = true := by decide +kernel
private theorem block5 : block page014 160 32 = true := by decide +kernel
private theorem block6 : block page014 192 32 = true := by decide +kernel
private theorem block7 : block page014 224 32 = true := by decide +kernel

theorem all_prices : page014.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts014.1 ▸ hi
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
end P014

namespace P015
open Row314Common13EvenData (page015 facts015)

private theorem block0 : block page015 0 32 = true := by decide +kernel
private theorem block1 : block page015 32 32 = true := by decide +kernel
private theorem block2 : block page015 64 32 = true := by decide +kernel
private theorem block3 : block page015 96 32 = true := by decide +kernel
private theorem block4 : block page015 128 32 = true := by decide +kernel
private theorem block5 : block page015 160 32 = true := by decide +kernel
private theorem block6 : block page015 192 32 = true := by decide +kernel
private theorem block7 : block page015 224 32 = true := by decide +kernel

theorem all_prices : page015.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts015.1 ▸ hi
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
end P015

end CollatzConjecture.Row314Common13EvenCompactPrices
