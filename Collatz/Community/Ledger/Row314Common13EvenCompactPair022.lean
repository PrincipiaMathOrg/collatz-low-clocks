import Collatz.Community.Ledger.Row314Common13EvenCompactWallet
import Collatz.Community.Ledger.Row314Common13EvenData044
import Collatz.Community.Ledger.Row314Common13EvenData045

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13EvenCompactWallet (block of_block routed)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace P044
open Row314Common13EvenData (page044 facts044)

private theorem block0 : block page044 0 32 = true := by decide +kernel
private theorem block1 : block page044 32 32 = true := by decide +kernel
private theorem block2 : block page044 64 32 = true := by decide +kernel
private theorem block3 : block page044 96 32 = true := by decide +kernel
private theorem block4 : block page044 128 32 = true := by decide +kernel
private theorem block5 : block page044 160 32 = true := by decide +kernel
private theorem block6 : block page044 192 32 = true := by decide +kernel
private theorem block7 : block page044 224 32 = true := by decide +kernel

theorem all_prices : page044.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts044.1 ▸ hi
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
end P044

namespace P045
open Row314Common13EvenData (page045 facts045)

private theorem block0 : block page045 0 32 = true := by decide +kernel
private theorem block1 : block page045 32 32 = true := by decide +kernel
private theorem block2 : block page045 64 32 = true := by decide +kernel
private theorem block3 : block page045 96 32 = true := by decide +kernel
private theorem block4 : block page045 128 32 = true := by decide +kernel
private theorem block5 : block page045 160 32 = true := by decide +kernel
private theorem block6 : block page045 192 32 = true := by decide +kernel
private theorem block7 : block page045 224 32 = true := by decide +kernel

theorem all_prices : page045.all routed = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < 256 := facts045.1 ▸ hi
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
end P045

end CollatzConjecture.Row314Common13EvenCompactPrices
