import Collatz.Community.Ledger.PureParityNormalizedCell

namespace CollatzConjecture.PureParityHighGapCell
open Function PureParityNormalizedCell PureParityPrefixSearch

set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

private theorem rejects48 :
    search 48 63 [false,false,false] [false,false,false] ⟨0,1⟩ ⟨6221197190099770184,49769577520798161473⟩ = false := by
  decide +kernel

theorem gap48 (t : ℕ) :
    shortcutStep^[66] (3^(808+66*t)-1) ≠ shortcutStep^[66] (3^(760+66*t)-1) := by
  apply excludes 63 48 49769577520798161473 (808+66*t) (760+66*t)
    (by omega) (by omega) (by omega)
    ⟨404+33*t,by omega⟩ ⟨380+33*t,by omega⟩
    (by decide) (by decide +kernel)
  exact rejects48

private theorem rejects54 :
    search 54 69 [false,false,false] [false,false,false] ⟨0,1⟩ ⟨198266750363106223157,1586134002904849785257⟩ = false := by
  decide +kernel

theorem gap54 (t : ℕ) :
    shortcutStep^[72] (3^(808+66*t)-1) ≠ shortcutStep^[72] (3^(754+66*t)-1) := by
  apply excludes 69 54 1586134002904849785257 (808+66*t) (754+66*t)
    (by omega) (by omega) (by omega)
    ⟨404+33*t,by omega⟩ ⟨377+33*t,by omega⟩
    (by decide) (by decide +kernel)
  exact rejects54

private theorem rejects60 :
    search 60 75 [false,false,false] [false,false,false] ⟨0,1⟩ ⟨17199823833442564957802,137598590667540519662417⟩ = false := by
  decide +kernel

theorem gap60 (t : ℕ) :
    shortcutStep^[78] (3^(808+66*t)-1) ≠ shortcutStep^[78] (3^(748+66*t)-1) := by
  apply excludes 75 60 137598590667540519662417 (808+66*t) (748+66*t)
    (by omega) (by omega) (by omega)
    ⟨404+33*t,by omega⟩ ⟨374+33*t,by omega⟩
    (by decide) (by decide +kernel)
  exact rejects60

private theorem rejects66 :
    search 66 81 [false,false,false] [false,false,false] ⟨0,1⟩ ⟨1896950921447897654021927,15175607371583181232175417⟩ = false := by
  decide +kernel

theorem gap66 (t : ℕ) :
    shortcutStep^[84] (3^(808+66*t)-1) ≠ shortcutStep^[84] (3^(742+66*t)-1) := by
  apply excludes 81 66 15175607371583181232175417 (808+66*t) (742+66*t)
    (by omega) (by omega) (by omega)
    ⟨404+33*t,by omega⟩ ⟨371+33*t,by omega⟩
    (by decide) (by decide +kernel)
  exact rejects66

#print axioms gap48
#print axioms gap54
#print axioms gap60
#print axioms gap66
end CollatzConjecture.PureParityHighGapCell
