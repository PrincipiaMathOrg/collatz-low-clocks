import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid009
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
open Row314Signed69APaidCore
open Row314Signed69AOffers

private def w992_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (992,4096) 12 false
  let g := ticket (992,4096) 12 true
  .leaf ⟨40,(327197695383697787,1350851717672992089),[g x48,f x49,g x50,f x51,g x52,f x53,f x368,f x369,f x370,g x118,g x56,f x371,f x372,g x373,f x34,g x33,g x32,f x31,g x30,g x139,g x446,g x1496,g x916,g x1497,g x1498,g x1499,f x6,f x1311,g x928,g x929,f x630,f x114,g x102,g x103,g x468,g x121],[]⟩
theorem leaf992_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 992 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w992_4096 992 4096 (by decide +kernel)

private def w2016_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2016,4096) 12 false
  let g := ticket (2016,4096) 12 true
  .leaf ⟨40,(664910624801945809,1350851717672992089),[g x48,f x49,g x50,f x51,g x52,f x53,f x368,f x369,f x370,g x118,g x56,f x371,f x372,g x373,f x34,g x33,g x32,f x31,g x30,g x139,g x446,g x1496,g x916,g x1497,g x1498,g x1499,g x57,g x114,g x630,f x727,g x696,g x697,g x698,g x121],[]⟩
theorem leaf2016_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2016 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2016_4096 2016 4096 (by decide +kernel)

private def w3040_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3040,4096) 12 false
  let g := ticket (3040,4096) 12 true
  .leaf ⟨40,(334207851406731277,450283905890997363),[g x48,f x49,g x50,f x51,g x52,f x53,f x368,f x369,f x370,g x118,g x56,f x371,f x372,g x373,f x34,g x33,g x32,f x31,g x30,g x139,g x446,g x1496,g x916,g x1497,g x1498,g x1499,f x6,f x1311,g x928,g x929,f x727,g x696,g x697,g x698,g x468,g x121],[]⟩
theorem leaf3040_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3040 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3040_4096 3040 4096 (by decide +kernel)

private def w4064_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4064,8192) 13 false
  let g := ticket (4064,8192) 13 true
  .leaf ⟨41,(6031514176372988342,12157665459056928801),[g x48,f x49,g x50,f x51,g x52,f x53,f x368,f x369,f x370,g x118,g x56,f x371,f x372,g x373,f x34,g x33,g x32,f x31,g x30,f x14,g x114,g x630,f x727,g x696,g x697,g x698,g x121],[]⟩
theorem leaf4064_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4064 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4064_8192 4064 8192 (by decide +kernel)

private def w8160_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (8160,8192) 13 false
  let g := ticket (8160,8192) 13 true
  .leaf ⟨41,(4036782301967150914,4052555153018976267),[g x48,f x49,g x50,f x60,g x59,g x58,f x122,g x123,g x124,g x125,f x126,g x127,g x25,f x110,g x902,g x82,g x83],[]⟩
theorem leaf8160_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 8160 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w8160_8192 8160 8192 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 992 1024 :=
  halves 992 1024 (halves 992 2048 (leaf992_4096 iv bk) (leaf3040_4096 iv bk)) (halves 2016 2048 (leaf2016_4096 iv bk) (halves 4064 4096 (leaf4064_8192 iv bk) (leaf8160_8192 iv bk)))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid009
