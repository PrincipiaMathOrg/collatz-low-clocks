import Collatz.Community.Ledger.PureParityNormalizedCell

namespace CollatzConjecture.PureParityGap24Cell
open Function PureParityNormalizedCell PureParityPrefixSearch

set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

private theorem rejects :
    search 24 39 [false,false,false] [false,false,false]
      ⟨0,1⟩ ⟨375099052388,3000792419105⟩ = false := by
  decide +kernel

theorem gap24 (t : ℕ) :
    shortcutStep^[42] (3^(808+66*t)-1) ≠ shortcutStep^[42] (3^(784+66*t)-1) := by
  apply excludes 39 24 3000792419105 (808+66*t) (784+66*t)
    (by omega) (by omega) (by omega)
    ⟨404+33*t,by omega⟩ ⟨392+33*t,by omega⟩
    (by decide) (by decide +kernel)
  exact rejects

#print axioms gap24
end CollatzConjecture.PureParityGap24Cell
