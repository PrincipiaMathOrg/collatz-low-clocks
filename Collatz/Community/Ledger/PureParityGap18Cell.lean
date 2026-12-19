import Collatz.Community.Ledger.PureParityNormalizedCell

namespace CollatzConjecture.PureParityGap18Cell
open Function PureParityNormalizedCell PureParityPrefixSearch

set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

private theorem rejects :
    search 18 33 [false,false,false] [false,false,false]
      ⟨0,1⟩ ⟨3821323807,30570590457⟩ = false := by
  decide +kernel

theorem gap18 (t : ℕ) :
    shortcutStep^[36] (3^(808+66*t)-1) ≠ shortcutStep^[36] (3^(790+66*t)-1) := by
  apply excludes 33 18 30570590457 (808+66*t) (790+66*t)
    (by omega) (by omega) (by omega)
    ⟨404+33*t,by omega⟩ ⟨395+33*t,by omega⟩
    (by decide) (by decide +kernel)
  exact rejects

#print axioms gap18
end CollatzConjecture.PureParityGap18Cell
