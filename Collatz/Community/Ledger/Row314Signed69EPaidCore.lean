import Collatz.Community.Ledger.Row314RegisteredPathCover

namespace CollatzConjecture.Row314Signed69EPaidCore
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314CostedPointed (K)
open ThreeLowPairRank (Q)
open Row314RegisteredPathCover
set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000

def buyer : Line := (147425683963320758674,159739999685311463424)
def face (j : ℕ) : ℕ := 147425683963320758674+159739999685311463424*j
inductive Slot where
  | w22
  | w775
  | w11174
  | w11175
  | w11176

def wallet : Slot → Line
  | .w22 => (161613874,301989888)
  | .w775 => (276931334962,463856467968)
  | .w11174 => (28639612107150130,68398419340689408)
  | .w11175 => (74233874581733182258,177288702931066945536)
  | .w11176 => (98978499442310892850,236384937241422594048)

abbrev Book := ∀ s : Slot, Stock (wallet s)

end CollatzConjecture.Row314Signed69EPaidCore
