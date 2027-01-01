import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid000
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

private def w0_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (0,512) 9 false
  let g := ticket (0,512) 9 true
  .leaf ⟨37,(2065281585546829,4052555153018976267),[f x50,f x562,g x563,g x564,f x565,g x36,g x35,f x34,g x48,f x203,g x204,g x446,f x447,g x231,g x232,f x89,g x5,g x6,g x7,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x8,f x38,g x39,f x666,f x417,f x418,g x96,g x667,g x623,g x11],[]⟩
theorem leaf0_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 0 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w0_512 0 512 (by decide +kernel)

private def w128_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (128,8192) 13 false
  let g := ticket (128,8192) 13 true
  .leaf ⟨41,(63450254365018181,4052555153018976267),[f x50,f x75,f x76,f x77,f x78,g x352,f x80,g x81,f x82,g x83,g x84,g x8,g x37,f x568,g x567,g x566,g x201,g x202,g x622],[]⟩
theorem leaf128_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 128 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w128_8192 128 8192 (by decide +kernel)

private def w256_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (256,512) 9 false
  let g := ticket (256,512) 9 true
  .leaf ⟨37,(6085028574285104888,12157665459056928801),[f x50,f x562,g x563,g x564,f x565,g x36,g x35,f x34,g x48,f x203,g x204,g x446,f x447,g x231,g x232,f x89,g x5,g x6,g x7,f x97,g x98,g x99,f x100,f x101,f x102,f x103,g x104,f x2,g x24,g x74,g x69],[]⟩
theorem leaf256_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 256 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w256_512 256 512 (by decide +kernel)

private def w384_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (384,512) 9 false
  let g := ticket (384,512) 9 true
  .leaf ⟨37,(1013827215449926343,1350851717672992089),[f x50,f x562,g x563,g x564,f x565,g x36,g x35,f x34,g x48,g x2,f x104,g x103,g x102,g x101,g x100,f x99,f x98,g x97,f x20,g x19,f x18,f x17,f x16,g x15,f x256,g x255,g x325,g x324,g x323,g x663,g x664,f x258,g x259,g x8,g x37,f x55],[]⟩
theorem leaf384_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 384 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w384_512 384 512 (by decide +kernel)

private def w640_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (640,1024) 10 false
  let g := ticket (640,1024) 10 true
  .leaf ⟨38,(7601638834288900745,12157665459056928801),[f x50,f x562,g x563,g x564,f x565,g x36,g x35,f x34,g x48,g x109,f x702,g x8,f x703],[]⟩
theorem leaf640_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 640 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w640_1024 640 1024 (by decide +kernel)

private def w1152_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1152,4096) 12 false
  let g := ticket (1152,4096) 12 true
  .leaf ⟨40,(10260353672863023860,36472996377170786403),[f x50,f x75,f x76,f x77,f x78,g x352,f x80,g x81,f x82,g x83,g x84,g x8,g x37,f x568,g x567,g x566,g x201,g x202,g x622,g x9,f x623,g x547,g x810,f x123,g x40],[]⟩
theorem leaf1152_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1152 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1152_4096 1152 4096 (by decide +kernel)

private def w2176_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2176,4096) 12 false
  let g := ticket (2176,4096) 12 true
  .leaf ⟨40,(6459534255718573487,12157665459056928801),[f x50,f x75,f x76,f x77,f x78,g x352,f x80,g x81,f x82,g x83,g x84,g x8,f x440],[]⟩
theorem leaf2176_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2176 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2176_4096 2176 4096 (by decide +kernel)

private def w3200_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3200,4096) 12 false
  let g := ticket (3200,4096) 12 true
  .leaf ⟨40,(9498950620482805687,12157665459056928801),[f x50,f x75,f x76,f x77,f x78,g x352,f x80,g x81,f x82,g x83,g x84,g x8,f x38,g x11],[]⟩
theorem leaf3200_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3200 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3200_4096 3200 4096 (by decide +kernel)

private def w4224_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4224,8192) 13 false
  let g := ticket (4224,8192) 13 true
  .leaf ⟨41,(6269183492623518944,12157665459056928801),[f x50,f x75,f x76,f x77,f x78,g x352,f x80,g x81,f x82,g x83,g x84,g x8,f x38,g x11],[]⟩
theorem leaf4224_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4224 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4224_8192 4224 8192 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 0 128 :=
  halves 0 128 (halves 0 256 (leaf0_512 iv bk) (leaf256_512 iv bk)) (halves 128 256 (halves 128 512 (halves 128 1024 (halves 128 2048 (halves 128 4096 (leaf128_8192 iv bk) (leaf4224_8192 iv bk)) (leaf2176_4096 iv bk)) (halves 1152 2048 (leaf1152_4096 iv bk) (leaf3200_4096 iv bk))) (leaf640_1024 iv bk)) (leaf384_512 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid000
