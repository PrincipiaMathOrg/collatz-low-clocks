import Collatz.Community.Ledger.PureParityNormalizedCell

namespace CollatzConjecture.PureParityMiddleGapCell
open Function PureParityNormalizedCell PureParityPrefixSearch

set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

-- These effective clocks are the normal-donor cells at original clock cap 84.

private theorem rejects30 :
    search 30 45 [false,false,false] [false,false,false]
      ⟨0,1⟩ ⟨14982680183217,119861441465737⟩ = false := by
  decide +kernel

theorem gap30 (t : ℕ) :
    shortcutStep^[48] (3^(808+66*t)-1) ≠ shortcutStep^[48] (3^(778+66*t)-1) := by
  apply excludes 45 30 119861441465737 (808+66*t) (778+66*t)
    (by omega) (by omega) (by omega)
    ⟨404+33*t,by omega⟩ ⟨389+33*t,by omega⟩
    (by decide) (by decide +kernel)
  exact rejects30

private theorem rejects36 :
    search 36 51 [false,false,false] [false,false,false]
      ⟨0,1⟩ ⟨362964966787654,2903719734301233⟩ = false := by
  decide +kernel

theorem gap36 (t : ℕ) :
    shortcutStep^[54] (3^(808+66*t)-1) ≠ shortcutStep^[54] (3^(772+66*t)-1) := by
  apply excludes 51 36 2903719734301233 (808+66*t) (772+66*t)
    (by omega) (by omega) (by omega)
    ⟨404+33*t,by omega⟩ ⟨386+33*t,by omega⟩
    (by decide) (by decide +kernel)
  exact rejects36

private theorem rejects42 :
    search 42 57 [false,false,false] [false,false,false]
      ⟨0,1⟩ ⟨91898023624028259,735184188992226073⟩ = false := by
  decide +kernel

theorem gap42 (t : ℕ) :
    shortcutStep^[60] (3^(808+66*t)-1) ≠ shortcutStep^[60] (3^(766+66*t)-1) := by
  apply excludes 57 42 735184188992226073 (808+66*t) (766+66*t)
    (by omega) (by omega) (by omega)
    ⟨404+33*t,by omega⟩ ⟨383+33*t,by omega⟩
    (by decide) (by decide +kernel)
  exact rejects42

#print axioms gap30
#print axioms gap36
#print axioms gap42
end CollatzConjecture.PureParityMiddleGapCell
