import Collatz.Community.Ledger.Row314RegisteredPathCover

namespace CollatzConjecture.Row314Signed69FPaidCore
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

def buyer : Line := (8910902742054891922,159739999685311463424)
def face (j : ℕ) : ℕ := 8910902742054891922+159739999685311463424*j
inductive Slot where
  | w775

def wallet : Slot → Line
  | .w775 => (276931334962,463856467968)

abbrev Book := ∀ s : Slot, Stock (wallet s)

end CollatzConjecture.Row314Signed69FPaidCore
