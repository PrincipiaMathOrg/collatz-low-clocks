import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid023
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
open Row314Signed69BPaidCore
open Row314Signed69BOffers

private def w1_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1,256) 8 false
  let g := ticket (1,256) 8 true
  .leaf ⟨36,(739290990280520,150094635296999121),[f x229,g x230,g x231,g x232,f x233,f x234,g x235,f x48,f x59,f x7,f x31,g x8,f x236,g x9,g x11],[]⟩
theorem leaf1_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1_256 1 256 (by decide +kernel)

private def w17_128 : Row314RegisteredPathCover.Tree Slot :=
  let g := ticket (17,128) 7 true
  .leaf ⟨35,(6746803797561977,50031545098999707),[g x2,g x8],[]⟩
theorem leaf17_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 17 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w17_128 17 128 (by decide +kernel)

private def w33_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (33,128) 7 false
  let g := ticket (33,128) 7 true
  .leaf ⟨35,(13000746934936940,50031545098999707),[g x2,g x8,f x37,f x38,g x39,g x40],[]⟩
theorem leaf33_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 33 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w33_128 33 128 (by decide +kernel)

private def w49_64 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (49,64) 6 false
  let g := ticket (49,64) 6 true
  .leaf ⟨34,(38509380144623807,50031545098999707),[g x2,g x26,f x27,g x28,f x29,f x30,g x8],[]⟩
theorem leaf49_64 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 49 64 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w49_64 49 64 (by decide +kernel)

private def w65_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (65,512) 9 false
  let g := ticket (65,512) 9 true
  .leaf ⟨37,(172183274165386352,1350851717672992089),[f x3,f x331,f x332,f x444,f x388,f x174,g x31,g x7,f x228,f x227,g x226,f x225,g x549,g x550,g x201,g x202,f x54,g x53,g x551,g x552],[]⟩
theorem leaf65_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 65 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w65_512 65 512 (by decide +kernel)

private def w81_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (81,128) 7 false
  let g := ticket (81,128) 7 true
  .leaf ⟨35,(10587525449020610,16677181699666569),[g x2,g x26,f x27,g x28,f x56,g x57,f x43,g x8],[]⟩
theorem leaf81_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 81 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w81_128 81 128 (by decide +kernel)

private def w97_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (97,512) 9 false
  let g := ticket (97,512) 9 true
  .leaf ⟨37,(85537168839982786,450283905890997363),[f x89,f x37,f x38,g x39,g x40],[]⟩
theorem leaf97_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 97 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w97_512 97 512 (by decide +kernel)

private def w129_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (129,512) 9 false
  let g := ticket (129,512) 9 true
  .leaf ⟨37,(113679912958170121,450283905890997363),[g x8,f x236,g x9,g x11],[]⟩
theorem leaf129_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 129 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w129_512 129 512 (by decide +kernel)

private def w193_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (193,1024) 10 false
  let g := ticket (193,1024) 10 true
  .leaf ⟨38,(254948101791817187,1350851717672992089),[f x3,f x412,f x411,f x269,g x5,g x6,f x31,g x24,g x25,f x58,g x455,f x478,f x10,g x11],[]⟩
theorem leaf193_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 193 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w193_1024 193 1024 (by decide +kernel)

private def w225_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (225,256) 8 false
  let g := ticket (225,256) 8 true
  .leaf ⟨36,(132072096875154751,150094635296999121),[g x2,g x26,f x27,g x28,f x56,g x57,f x303,f x304,g x309,g x310,g x44,g x41,f x77,f x89,f x37,f x38,f x39,g x40],[]⟩
theorem leaf225_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 225 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w225_256 225 256 (by decide +kernel)

private def w321_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (321,512) 9 false
  let g := ticket (321,512) 9 true
  .leaf ⟨37,(282536377667294132,450283905890997363),[f x3,f x331,f x332,f x444,f x388,f x174,g x24,g x25,f x58,f x445,g x69],[]⟩
theorem leaf321_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 321 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w321_512 321 512 (by decide +kernel)

private def w353_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (353,512) 9 false
  let g := ticket (353,512) 9 true
  .leaf ⟨37,(932037365356444403,1350851717672992089),[g x2,g x435,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x77,f x89,f x37,f x38,g x39,g x40],[]⟩
theorem leaf353_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 353 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w353_512 353 512 (by decide +kernel)

private def w385_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (385,512) 9 false
  let g := ticket (385,512) 9 true
  .leaf ⟨37,(1016465597711006408,1350851717672992089),[g x488,f x489,g x232,f x233,g x59,g x48,f x490,g x491,f x7,f x31,g x8,f x236,g x9,g x11],[]⟩
theorem leaf385_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 385 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w385_512 385 512 (by decide +kernel)

private def w449_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (449,512) 9 false
  let g := ticket (449,512) 9 true
  .leaf ⟨37,(3555966187260391256,4052555153018976267),[f x3,f x412,f x411,f x269,g x5,g x6,f x31,g x24,g x25,f x58,g x455,f x492,g x493,g x69],[]⟩
theorem leaf449_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 449 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w449_512 449 512 (by decide +kernel)

private def w705_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (705,2048) 11 false
  let g := ticket (705,2048) 11 true
  .leaf ⟨39,(4186682822827409543,12157665459056928801),[f x825,g x809],[]⟩
theorem leaf705_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 705 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w705_2048 705 2048 (by decide +kernel)

private def w1729_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1729,2048) 11 false
  let g := ticket (1729,2048) 11 true
  .leaf ⟨39,(3421838517451957981,4052555153018976267),[f x3,f x412,f x411,f x269,g x5,g x6,f x31,g x24,g x25,f x58,f x861,g x55],[]⟩
theorem leaf1729_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1729 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1729_2048 1729 2048 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1 16 :=
  halves 1 16 (halves 1 32 (halves 1 64 (halves 1 128 (leaf1_256 iv bk) (halves 129 256 (leaf129_512 iv bk) (leaf385_512 iv bk))) (halves 65 128 (halves 65 256 (leaf65_512 iv bk) (leaf321_512 iv bk)) (halves 193 256 (halves 193 512 (leaf193_1024 iv bk) (halves 705 1024 (leaf705_2048 iv bk) (leaf1729_2048 iv bk))) (leaf449_512 iv bk)))) (halves 33 64 (leaf33_128 iv bk) (halves 97 128 (halves 97 256 (leaf97_512 iv bk) (leaf353_512 iv bk)) (leaf225_256 iv bk)))) (halves 17 32 (halves 17 64 (leaf17_128 iv bk) (leaf81_128 iv bk)) (leaf49_64 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid023
