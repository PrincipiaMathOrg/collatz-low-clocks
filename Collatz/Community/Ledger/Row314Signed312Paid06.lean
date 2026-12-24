import Collatz.Community.Ledger.Row314Signed312PaidCore

namespace CollatzConjecture.Row314Signed312Paid06
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314CostedPointed (K)
open ThreeLowPairRank (Q)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

open Row314Signed312PaidCore

private abbrev b6_16 : Line := comp buyer (6,16)
theorem leaf6_16 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 6 16 := by
  have left := ordinary iv b6_16 b6_16 (519712722785914022,1350851717672992089) 30 (by decide +kernel)
  have right := ordinary iv b6_16 (upper b6_16) (6416206454147086,16677181699666569) 30 (by decide +kernel)
  have e0 := buy iv bk b6_16 .w9 (81218829181188,211106232532992) (519712722785914022,1350851717672992089) (6416206454147087,16677181699666569) 73 (by decide +kernel)
  have e1 := buy iv bk b6_16 .w37 (45685591414418,118747255799808) (6416206454147087,16677181699666569) (14032243515219676804,36472996377170786403) 74 (by decide +kernel)
  have e2 := buy iv bk b6_16 .w2886 (45685591414418,118747255799808) (14032243515219676804,36472996377170786403) (1559138168357741870,4052555153018976267) 72 (by decide +kernel)
  have e3 := buy iv bk b6_16 .w83 (9868087745514379,25649407252758528) (173237574261971321,450283905890997363) (1559138168357741870,4052555153018976267) 71 (by decide +kernel)
  have e4 := buy iv bk b6_16 .w48 (4934043872757189,12824703626379264) (173237574261971321,450283905890997363) (57745858087323773,150094635296999121) 71 (by decide +kernel)
  have e5 := buy iv bk b6_16 .w9 (6930673423461402,18014398509481984) (6416206454147086,16677181699666569) (57745858087323773,150094635296999121) 81 (by decide +kernel)
  exact closeCarryLeaf 6 16 (chain left (chain e0 (chain e1 (chain e2 (chain (flip e3) (chain e4 (chain (flip e5) (flip right))))))))

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 6 16 :=
  leaf6_16 iv bk

#print axioms cover
end CollatzConjecture.Row314Signed312Paid06
