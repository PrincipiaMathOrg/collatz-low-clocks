import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid084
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

private def w17_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (17,512) 9 false
  let g := ticket (17,512) 9 true
  .leaf ⟨37,(5017650946280132,150094635296999121),[f x29,f x165,g x166,g x78,f x253,g x254,f x255,g x256,f x72,g x71,f x119,f x210,f x89,g x90,g x91],[]⟩
theorem leaf17_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 17 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w17_512 17 512 (by decide +kernel)

private def w145_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (145,1024) 10 false
  let g := ticket (145,1024) 10 true
  .leaf ⟨38,(191435893967384606,1350851717672992089),[f x29,f x165,g x166,g x78,f x253,g x254,f x255,g x256,f x72,g x71,f x119,f x210,f x89,g x90,g x91],[]⟩
theorem leaf145_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 145 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w145_1024 145 1024 (by decide +kernel)

private def w273_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (273,512) 9 false
  let g := ticket (273,512) 9 true
  .leaf ⟨37,(240194905784339078,450283905890997363),[f x29,f x165,g x166,g x78,f x253,g x254,f x255,g x256,f x72,g x71,f x5,g x13,f x215,f x214,g x415,g x416,g x417,f x221,g x220,f x236,f x12,f x89,g x90,g x91],[]⟩
theorem leaf273_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 273 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w273_512 273 512 (by decide +kernel)

private def w401_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (401,512) 9 false
  let g := ticket (401,512) 9 true
  .leaf ⟨37,(1058297646771265256,1350851717672992089),[f x29,f x165,g x166,g x78,f x253,g x254,f x255,g x256,f x72,g x71,f x119,g x118,f x51,g x52,f x428,g x429,f x430,f x431,f x122,g x123,g x124,g x125,f x126,g x127,f x89,g x90,g x91],[]⟩
theorem leaf401_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 401 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w401_512 401 512 (by decide +kernel)

private def w657_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (657,1024) 10 false
  let g := ticket (657,1024) 10 true
  .leaf ⟨38,(288953917601293550,450283905890997363),[f x3,f x4,g x200,f x84,g x124,g x125,f x126,g x127,f x89,g x90,g x91],[]⟩
theorem leaf657_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 657 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w657_1024 657 1024 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 17 128 :=
  halves 17 128 (halves 17 256 (leaf17_512 iv bk) (leaf273_512 iv bk)) (halves 145 256 (halves 145 512 (leaf145_1024 iv bk) (leaf657_1024 iv bk)) (leaf401_512 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid084
