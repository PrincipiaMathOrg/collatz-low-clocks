import Collatz.Ledger.MixedResiduesMore

namespace Rho9Witness

open CollatzConjecture

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem rho9_merge_s83 :
    shortcutStep^[83] 9538459090370542923904239 = 172051154376074469205360832 ∧
    shortcutStep^[83] (9 * 9538459090370542923904239) = 172051154376074469205360832 := by
  decide

#print axioms rho9_merge_s83

end Rho9Witness
