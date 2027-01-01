import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid000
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

private def w0_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (0,8192) 13 false
  let g := ticket (0,8192) 13 true
  .leaf ⟨41,(516982631895206,36472996377170786403),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x33,g x32,f x31,g x30,f x14,f x339,g x660,g x82,g x83],[]⟩
theorem leaf0_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 0 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w0_8192 0 8192 (by decide +kernel)

private def w512_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (512,2048) 11 false
  let g := ticket (512,2048) 11 true
  .leaf ⟨39,(1013368558313364158,4052555153018976267),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x33,g x32,f x31,g x30,f x14,f x17,g x16,f x486,g x487],[]⟩
theorem leaf512_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 512 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w512_2048 512 2048 (by decide +kernel)

private def w1024_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1024,4096) 12 false
  let g := ticket (1024,4096) 12 true
  .leaf ⟨40,(3039761019852162337,12157665459056928801),[f x118,f x210,f x1260,f x1261,f x1262,g x1263],[]⟩
theorem leaf1024_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1024 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1024_4096 1024 4096 (by decide +kernel)

private def w1536_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1536,4096) 12 false
  let g := ticket (1536,4096) 12 true
  .leaf ⟨40,(1519823067411426146,4052555153018976267),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x33,g x32,f x31,g x30,f x14,f x17,f x676,g x530,f x1283,f x90,g x91],[]⟩
theorem leaf1536_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1536 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1536_4096 1536 4096 (by decide +kernel)

private def w2048_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2048,4096) 12 false
  let g := ticket (2048,4096) 12 true
  .leaf ⟨40,(2026392461538798179,4052555153018976267),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x33,g x32,f x31,g x30,f x14],[]⟩
theorem leaf2048_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2048 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2048_4096 2048 4096 (by decide +kernel)

private def w3072_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3072,8192) 13 false
  let g := ticket (3072,8192) 13 true
  .leaf ⟨41,(41033671872212820320,109418989131512359209),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x110,f x25,g x169,f x1262,g x1263],[]⟩
theorem leaf3072_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3072 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3072_8192 3072 8192 (by decide +kernel)

private def w3584_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3584,8192) 13 false
  let g := ticket (3584,8192) 13 true
  .leaf ⟨41,(1773050321960457140,4052555153018976267),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x33,g x32,f x31,g x30,f x14,f x17,f x676,g x530,f x365,f x363,f x399,g x400,f x401],[]⟩
theorem leaf3584_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3584 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3584_8192 3584 8192 (by decide +kernel)

private def w4096_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4096,8192) 13 false
  let g := ticket (4096,8192) 13 true
  .leaf ⟨41,(6079005057072429469,12157665459056928801),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x33,g x32,f x31,g x30,f x14,f x101,g x102,g x103,g x468,g x121],[]⟩
theorem leaf4096_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4096 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4096_8192 4096 8192 (by decide +kernel)

private def w7168_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7168,8192) 13 false
  let g := ticket (7168,8192) 13 true
  .leaf ⟨41,(31914388812656333308,36472996377170786403),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x33,g x32,f x31,g x30,f x14,f x101,g x102,g x103,g x169,f x1262,g x1263],[]⟩
theorem leaf7168_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7168 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7168_8192 7168 8192 (by decide +kernel)

private def w7680_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7680,16384) 14 false
  let g := ticket (7680,16384) 14 true
  .leaf ⟨42,(1899663949234972637,4052555153018976267),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x33,g x32,f x31,g x30,f x14,f x17,f x676,g x530,f x6,g x82,g x83],[]⟩
theorem leaf7680_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7680 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7680_16384 7680 16384 (by decide +kernel)

private def w15872_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (15872,32768) 15 false
  let g := ticket (15872,32768) 15 true
  .leaf ⟨43,(654323587624076795,1350851717672992089),[f x71,g x72,f x46,f x432,f x433],[]⟩
theorem leaf15872_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 15872 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w15872_32768 15872 32768 (by decide +kernel)

private def w32256_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (32256,32768) 15 false
  let g := ticket (32256,32768) 15 true
  .leaf ⟨43,(3989248339381718519,4052555153018976267),[f x71,g x72,f x46,f x21,f x22,f x23,g x24,g x33,g x32,f x31,g x30,f x14,f x17,f x676,g x530,f x1,g x510],[]⟩
theorem leaf32256_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 32256 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w32256_32768 32256 32768 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 0 512 :=
  halves 0 512 (halves 0 1024 (halves 0 2048 (halves 0 4096 (leaf0_8192 iv bk) (leaf4096_8192 iv bk)) (leaf2048_4096 iv bk)) (halves 1024 2048 (leaf1024_4096 iv bk) (halves 3072 4096 (leaf3072_8192 iv bk) (leaf7168_8192 iv bk)))) (halves 512 1024 (leaf512_2048 iv bk) (halves 1536 2048 (leaf1536_4096 iv bk) (halves 3584 4096 (leaf3584_8192 iv bk) (halves 7680 8192 (leaf7680_16384 iv bk) (halves 15872 16384 (leaf15872_32768 iv bk) (leaf32256_32768 iv bk))))))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid000
