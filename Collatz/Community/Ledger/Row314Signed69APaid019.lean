import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid019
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

private def w136_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (136,512) 9 false
  let g := ticket (136,512) 9 true
  .leaf ⟨37,(119708782528349548,450283905890997363),[f x71,g x72,f x73,f x74,f x382,g x381,g x380,g x54,g x53,f x52,g x51,g x56,g x55,f x34,g x33,g x32,f x31,g x30,g x191,f x87,f x442,f x159,f x158,f x443,g x139,g x444,f x445,g x446,f x89,g x91],[]⟩
theorem leaf136_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 136 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w136_512 136 512 (by decide +kernel)

private def w392_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (392,2048) 11 false
  let g := ticket (392,2048) 11 true
  .leaf ⟨39,(775914154816158517,4052555153018976267),[f x20,g x720,f x1172,f x1173,g x138,g x137,g x136,f x44,f x45,f x46,f x21,f x22,f x23,g x24,g x56,g x55,f x34,g x33,g x32,f x31,g x30,f x5,g x246,g x443,g x158,g x159,f x89,g x91],[]⟩
theorem leaf392_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 392 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w392_2048 392 2048 (by decide +kernel)

private def w904_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (904,2048) 11 false
  let g := ticket (904,2048) 11 true
  .leaf ⟨39,(1789052943070902584,4052555153018976267),[f x71,g x72,f x596,f x595,g x138,g x137,g x136,f x44,f x45,f x46,f x21,f x22,f x23,g x24,g x56,g x55,g x18,f x89,g x91],[]⟩
theorem leaf904_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 904 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w904_2048 904 2048 (by decide +kernel)

private def w1416_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1416,2048) 11 false
  let g := ticket (1416,2048) 11 true
  .leaf ⟨39,(8406575193976939952,12157665459056928801),[f x20,g x720,f x1172,f x1173,g x138,g x137,g x136,f x44,f x45,f x46,f x21,f x22,f x23,g x24,g x56,g x55,f x34,g x33,g x32,f x31,g x30,f x5,g x246,f x161,g x162,f x1,g x510,f x512,g x481,g x2,f x89,g x91],[]⟩
theorem leaf1416_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1416 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1416_2048 1416 2048 (by decide +kernel)

private def w1928_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1928,2048) 11 false
  let g := ticket (1928,2048) 11 true
  .leaf ⟨39,(1271776839860130239,1350851717672992089),[f x71,g x72,f x596,f x595,g x138,g x137,g x136,f x44,f x45,f x46,f x21,f x22,f x23,g x24,g x56,g x55,f x34,g x33,g x32,f x31,g x30,f x5,g x246,f x89,g x91],[]⟩
theorem leaf1928_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1928 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1928_2048 1928 2048 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 136 256 :=
  halves 136 256 (leaf136_512 iv bk) (halves 392 512 (halves 392 1024 (leaf392_2048 iv bk) (leaf1416_2048 iv bk)) (halves 904 1024 (leaf904_2048 iv bk) (leaf1928_2048 iv bk)))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid019
