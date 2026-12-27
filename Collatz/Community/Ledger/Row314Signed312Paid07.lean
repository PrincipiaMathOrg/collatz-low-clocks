import Collatz.Community.Ledger.Row314Signed312PaidCore

namespace CollatzConjecture.Row314Signed312Paid07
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

private abbrev b7_32 : Line := comp buyer (7,32)
theorem leaf7_32 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 7 32 := by
  have left := ordinary iv b7_32 b7_32 (906211432710714041,4052555153018976267) 31 (by decide +kernel)
  have right := ordinary iv b7_32 (upper b7_32) (33563386396693109,150094635296999121) 31 (by decide +kernel)
  have e0 := buy iv bk b7_32 .w9 (94412968714500,422212465065984) (906211432710714041,4052555153018976267) (1243088385062708,5559060566555523) 74 (by decide +kernel)
  have e1 := buy iv bk b7_32 .w48 (17702431633968,79164837199872) (1243088385062708,5559060566555523) (2718634298132141828,12157665459056928801) 70 (by decide +kernel)
  have e2 := buy iv bk b7_32 .w9 (48339439981824158,216172782113783808) (2718634298132141828,12157665459056928801) (2718634298132141819,12157665459056928801) 83 (by decide +kernel)
  have e3 := buy iv bk b7_32 .w86 (11471175698811787,51298814505517056) (302070477570237983,1350851717672992089) (2718634298132141819,12157665459056928801) 73 (by decide +kernel)
  have e4 := buy iv bk b7_32 .w83 (11471175698811787,51298814505517056) (302070477570237983,1350851717672992089) (24467708683189276460,109418989131512359209) 72 (by decide +kernel)
  have e5 := buy iv bk b7_32 .w2886 (53107294901906,237494511599616) (73403126049567829295,328256967394537077627) (24467708683189276460,109418989131512359209) 73 (by decide +kernel)
  have e6 := buy iv bk b7_32 .w37 (53107294901906,237494511599616) (11187795465564371,50031545098999707) (73403126049567829295,328256967394537077627) 75 (by decide +kernel)
  have e7 := buy iv bk b7_32 .w9 (8056573330304026,36028797018963968) (11187795465564371,50031545098999707) (33563386396693109,150094635296999121) 82 (by decide +kernel)
  exact closeCarryLeaf 7 32 (chain left (chain e0 (chain e1 (chain e2 (chain (flip e3) (chain e4 (chain (flip e5) (chain (flip e6) (chain e7 (flip right))))))))))

private abbrev b23_32 : Line := comp buyer (23,32)
theorem leaf23_32 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 23 32 := by
  have left := ordinary iv b23_32 b23_32 (977496336406734058,1350851717672992089) 31 (by decide +kernel)
  have right := ordinary iv b23_32 (upper b23_32) (325832112135578009,450283905890997363) 31 (by decide +kernel)
  have e0 := buy iv bk b23_32 .w9 (305519201247492,422212465065984) (977496336406734058,1350851717672992089) (12067856005021409,16677181699666569) 74 (by decide +kernel)
  have e1 := buy iv bk b23_32 .w18 (4773737519492,6597069766656) (12067856005021409,16677181699666569) (325832112135578009,450283905890997363) 73 (by decide +kernel)
  exact closeCarryLeaf 23 32 (chain left (chain e0 (chain e1 (flip right))))

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 7 16 :=
  halves 7 16 (leaf7_32 iv bk) (leaf23_32 iv bk)

#print axioms cover
end CollatzConjecture.Row314Signed312Paid07
