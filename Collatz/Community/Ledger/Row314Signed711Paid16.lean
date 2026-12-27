import Collatz.Community.Ledger.Row314Signed711PaidCore

namespace CollatzConjecture.Row314Signed711Paid16
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314CostedPointed (K)
open ThreeLowPairRank (Q)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

open Row314Signed711PaidCore

private abbrev b6_32 : Line := comp buyer (6,32)
theorem leaf6_32 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 6 32 := by
  have left := ordinary iv b6_32 b6_32 (96385893061219771,450283905890997363) 42 (by decide +kernel)
  have right := ordinary iv b6_32 (upper b6_32) (289157679183659287,1350851717672992089) 42 (by decide +kernel)
  have e0 := buy iv bk b6_32 .w9 (180754075260310,844424930131968) (96385893061219771,450283905890997363) (7807257337958799248,36472996377170786403) 75 (by decide +kernel)
  have e1 := buy iv bk b6_32 .w35 (1220090008007094,5699868278390784) (3569847891156290,16677181699666569) (7807257337958799248,36472996377170786403) 78 (by decide +kernel)
  have e2 := buy iv bk b6_32 .w4002 (12709270916740,59373627899904) (3569847891156290,16677181699666569) (210795948124887617792,984770902183611232881) 79 (by decide +kernel)
  have e3 := buy iv bk b6_32 .w4210 (12709270916740,59373627899904) (289157679183659287,1350851717672992089) (210795948124887617792,984770902183611232881) 76 (by decide +kernel)
  exact closeCarryLeaf 6 32 (chain left (chain e0 (chain (flip e1) (chain e2 (chain (flip e3) (flip right))))))

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 6 32 :=
  leaf6_32 iv bk

#print axioms cover
end CollatzConjecture.Row314Signed711Paid16
