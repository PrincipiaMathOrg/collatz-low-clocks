import Collatz.Community.Ledger.Row314RegisteredPathCover

namespace CollatzConjecture.Row314Signed69DPaidCore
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

def buyer : Line := (292838417441505440146,319479999370622926848)
def face (j : ℕ) : ℕ := 292838417441505440146+319479999370622926848*j
inductive Slot where
  | w775
  | w11174
  | w11175

def wallet : Slot → Line
  | .w775 => (276931334962,463856467968)
  | .w11174 => (28639612107150130,68398419340689408)
  | .w11175 => (29326962797721750322,70039981404865953792)

abbrev Book := ∀ s : Slot, Stock (wallet s)

end CollatzConjecture.Row314Signed69DPaidCore
