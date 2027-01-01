import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid001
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

private def w256_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (256,4096) 12 false
  let g := ticket (256,4096) 12 true
  .leaf ⟨40,(760198746278988188,12157665459056928801),[f x3,f x5,g x13,f x224,f x586,g x167,f x6,g x1310,f x1311,g x928,g x929,g x82,g x83],[]⟩
theorem leaf256_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 256 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w256_4096 256 4096 (by decide +kernel)

private def w768_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (768,2048) 11 false
  let g := ticket (768,2048) 11 true
  .leaf ⟨39,(506645984146912064,1350851717672992089),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x33,g x32,f x31,g x30,f x1039,g x1040,f x1041,f x398,f x399,g x400,f x401],[]⟩
theorem leaf768_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 768 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w768_2048 768 2048 (by decide +kernel)

private def w1280_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1280,8192) 13 false
  let g := ticket (1280,8192) 13 true
  .leaf ⟨41,(633269185173870065,4052555153018976267),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x110,f x25,g x82,g x83],[]⟩
theorem leaf1280_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1280 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1280_8192 1280 8192 (by decide +kernel)

private def w1792_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1792,4096) 12 false
  let g := ticket (1792,4096) 12 true
  .leaf ⟨40,(197011973830568018,450283905890997363),[f x71,g x72,f x46,f x69,f x68,g x67,f x130,g x131,f x398,f x399,g x400,f x401],[]⟩
theorem leaf1792_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1792 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1792_4096 1792 4096 (by decide +kernel)

private def w2304_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2304,8192) 13 false
  let g := ticket (2304,8192) 13 true
  .leaf ⟨41,(1139838579301242098,4052555153018976267),[f x71,g x72,f x46,f x69,f x68,g x67,f x130,g x131,f x274,f x163,g x164,g x1285,f x1017,f x510,g x1,g x57,f x582],[]⟩
theorem leaf2304_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2304 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2304_8192 2304 8192 (by decide +kernel)

private def w3328_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3328,4096) 12 false
  let g := ticket (3328,4096) 12 true
  .leaf ⟨40,(3292815946857228263,4052555153018976267),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x110,f x25,g x238,f x365,g x361,f x360,g x359,g x82,g x83],[]⟩
theorem leaf3328_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3328 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3328_4096 3328 4096 (by decide +kernel)

private def w3840_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3840,16384) 14 false
  let g := ticket (3840,16384) 14 true
  .leaf ⟨42,(2849539005738450224,12157665459056928801),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x110,f x25,f x731,g x1674,f x1637,f x398,f x399,g x400,f x401],[]⟩
theorem leaf3840_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3840 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3840_16384 3840 16384 (by decide +kernel)

private def w5376_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5376,8192) 13 false
  let g := ticket (5376,8192) 13 true
  .leaf ⟨41,(886515587227786066,1350851717672992089),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x33,g x32,f x31,g x30,f x633,f x918,f x398,f x399,g x400,f x401,g x114,g x630,g x82,g x83],[]⟩
theorem leaf5376_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5376 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5376_8192 5376 8192 (by decide +kernel)

private def w6400_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (6400,32768) 15 false
  let g := ticket (6400,32768) 15 true
  .leaf ⟨43,(21371284051722429065,109418989131512359209),[f x71,g x72,f x46,f x69,f x68,g x67,f x130,g x131,f x398,f x399,g x400,f x401,g x114,g x630,g x82,g x83],[]⟩
theorem leaf6400_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 6400 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w6400_32768 6400 32768 (by decide +kernel)

private def w7936_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7936,8192) 13 false
  let g := ticket (7936,8192) 13 true
  .leaf ⟨41,(1308656749000596094,1350851717672992089),[f x3,f x5,g x13,f x221,g x1385,g x139,g x274,f x398,f x399,g x400,f x401],[]⟩
theorem leaf7936_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7936 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7936_8192 7936 8192 (by decide +kernel)

private def w12032_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (12032,16384) 14 false
  let g := ticket (12032,16384) 14 true
  .leaf ⟨42,(2976123911755638208,4052555153018976267),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x33,g x32,f x31,g x30,f x235,f x398,f x399,g x400,f x401],[]⟩
theorem leaf12032_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 12032 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w12032_16384 12032 16384 (by decide +kernel)

private def w14592_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (14592,32768) 15 false
  let g := ticket (14592,32768) 15 true
  .leaf ⟨43,(5414003481622279874,12157665459056928801),[f x71,g x72,f x46,f x69,f x68,g x67,f x130,g x131,f x398,f x399,g x400,f x401,f x80,g x897,g x83],[]⟩
theorem leaf14592_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 14592 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w14592_32768 14592 32768 (by decide +kernel)

private def w22784_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (22784,32768) 15 false
  let g := ticket (22784,32768) 15 true
  .leaf ⟨43,(25360259539159536223,36472996377170786403),[f x71,g x72,f x46,f x69,f x68,g x67,f x130,g x131,f x1702,f x1703,g x1704,f x1687,g x1667,g x1171,f x186,f x1512,f x185,g x82,g x83],[]⟩
theorem leaf22784_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 22784 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w22784_32768 22784 32768 (by decide +kernel)

private def w30976_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (30976,32768) 15 false
  let g := ticket (30976,32768) 15 true
  .leaf ⟨43,(34478508633452232824,36472996377170786403),[f x71,g x72,f x46,f x69,f x68,g x67,f x130,g x131,f x274,f x163],[]⟩
theorem leaf30976_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 30976 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w30976_32768 30976 32768 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 256 512 :=
  halves 256 512 (halves 256 1024 (halves 256 2048 (leaf256_4096 iv bk) (halves 2304 4096 (leaf2304_8192 iv bk) (halves 6400 8192 (halves 6400 16384 (leaf6400_32768 iv bk) (leaf22784_32768 iv bk)) (halves 14592 16384 (leaf14592_32768 iv bk) (leaf30976_32768 iv bk))))) (halves 1280 2048 (halves 1280 4096 (leaf1280_8192 iv bk) (leaf5376_8192 iv bk)) (leaf3328_4096 iv bk))) (halves 768 1024 (leaf768_2048 iv bk) (halves 1792 2048 (leaf1792_4096 iv bk) (halves 3840 4096 (halves 3840 8192 (leaf3840_16384 iv bk) (leaf12032_16384 iv bk)) (leaf7936_8192 iv bk))))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid001
