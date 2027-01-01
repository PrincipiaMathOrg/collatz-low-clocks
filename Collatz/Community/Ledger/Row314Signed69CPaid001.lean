import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid001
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
open Row314Signed69CPaidCore
open Row314Signed69COffers

private def w32_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (32,2048) 11 false
  let g := ticket (32,2048) 11 true
  .leaf ⟨44,(15469437804534846326,984770902183611232881),[g x0,f x1,g x2,f x3,g x4],[]⟩
theorem leaf32_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 32 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w32_2048 32 2048 (by decide +kernel)

private def w288_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (288,2048) 11 false
  let g := ticket (288,2048) 11 true
  .leaf ⟨44,(1247092205197376253923,8862938119652501095929),[f x5,f x6,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf288_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 288 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w288_2048 288 2048 (by decide +kernel)

private def w544_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (544,4096) 12 false
  .leaf ⟨45,(130831081675218827273,984770902183611232881),[f x5,f x6],[]⟩
theorem leaf544_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 544 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w544_4096 544 4096 (by decide +kernel)

private def w800_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (800,1024) 10 false
  let g := ticket (800,1024) 10 true
  .leaf ⟨43,(769517052246778117312,984770902183611232881),[g x0,f x1,g x2,f x3,g x4],[]⟩
theorem leaf800_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 800 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w800_1024 800 1024 (by decide +kernel)

private def w1056_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1056,4096) 12 false
  let g := ticket (1056,4096) 12 true
  .leaf ⟨45,(84642481482723410461,328256967394537077627),[g x0,f x144,f x1,g x2,f x3,g x4],[]⟩
theorem leaf1056_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1056 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1056_4096 1056 4096 (by decide +kernel)

private def w1312_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1312,8192) 13 false
  let g := ticket (1312,8192) 13 true
  .leaf ⟨46,(1419640316255906700472,8862938119652501095929),[f x46,g x47,f x63,f x64,g x32,f x1,g x2,f x3,g x4],[]⟩
theorem leaf1312_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1312 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1312_8192 1312 8192 (by decide +kernel)

private def w1568_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1568,8192) 13 false
  .leaf ⟨46,(565535710831682453240,2954312706550833698643),[f x5,f x6],[]⟩
theorem leaf1568_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1568 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1568_8192 1568 8192 (by decide +kernel)

private def w2592_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2592,4096) 12 false
  let g := ticket (2592,4096) 12 true
  .leaf ⟨45,(1869649598301073331141,2954312706550833698643),[f x46,g x47,g x19],[]⟩
theorem leaf2592_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2592 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2592_4096 2592 4096 (by decide +kernel)

private def w3104_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3104,8192) 13 false
  let g := ticket (3104,8192) 13 true
  .leaf ⟨46,(373156447769987923912,984770902183611232881),[f x5,f x6,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf3104_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3104 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3104_8192 3104 8192 (by decide +kernel)

private def w3360_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3360,8192) 13 false
  let g := ticket (3360,8192) 13 true
  .leaf ⟨46,(1211791615389677324818,2954312706550833698643),[f x5,f x6,g x198,g x29,g x35,f x1,g x2,f x3,g x4],[]⟩
theorem leaf3360_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3360 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3360_8192 3360 8192 (by decide +kernel)

private def w3616_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3616,4096) 12 false
  let g := ticket (3616,4096) 12 true
  .leaf ⟨45,(7824683324816345267405,8862938119652501095929),[g x0,f x1,g x2,f x3,g x4],[]⟩
theorem leaf3616_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3616 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3616_4096 3616 4096 (by decide +kernel)

private def w5408_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5408,16384) 14 false
  let g := ticket (5408,16384) 14 true
  .leaf ⟨47,(8776664064123235872655,26588814358957503287787),[f x5,f x6,g x198,g x29,g x35,f x1,g x2,f x3,g x4],[]⟩
theorem leaf5408_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5408 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5408_16384 5408 16384 (by decide +kernel)

private def w5664_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5664,8192) 13 false
  let g := ticket (5664,8192) 13 true
  .leaf ⟨46,(6128076192321297907685,8862938119652501095929),[f x46,g x47,g x19],[]⟩
theorem leaf5664_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5664 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5664_8192 5664 8192 (by decide +kernel)

private def w7200_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7200,8192) 13 false
  let g := ticket (7200,8192) 13 true
  .leaf ⟨46,(2596625696585380621058,2954312706550833698643),[f x46,g x47,f x18,f x12,g x17],[]⟩
theorem leaf7200_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7200 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7200_8192 7200 8192 (by decide +kernel)

private def w7456_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7456,8192) 13 false
  let g := ticket (7456,8192) 13 true
  .leaf ⟨46,(8066843905995282522419,8862938119652501095929),[f x46,g x47,g x19,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf7456_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7456 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7456_8192 7456 8192 (by decide +kernel)

private def w13600_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (13600,32768) 15 false
  let g := ticket (13600,32768) 15 true
  .leaf ⟨48,(33106606865402981274823,79766443076872509863361),[f x46,g x47,g x19,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf13600_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 13600 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w13600_32768 13600 32768 (by decide +kernel)

private def w29984_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (29984,32768) 15 false
  let g := ticket (29984,32768) 15 true
  .leaf ⟨48,(218969485211517708619511,239299329230617529590083),[f x46,g x47,g x247,f x263,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf29984_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 29984 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w29984_32768 29984 32768 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 32 256 :=
  halves 32 256 (halves 32 512 (halves 32 1024 (leaf32_2048 iv bk) (halves 1056 2048 (leaf1056_4096 iv bk) (halves 3104 4096 (leaf3104_8192 iv bk) (leaf7200_8192 iv bk)))) (halves 544 1024 (halves 544 2048 (leaf544_4096 iv bk) (leaf2592_4096 iv bk)) (halves 1568 2048 (halves 1568 4096 (leaf1568_8192 iv bk) (leaf5664_8192 iv bk)) (leaf3616_4096 iv bk)))) (halves 288 512 (halves 288 1024 (leaf288_2048 iv bk) (halves 1312 2048 (halves 1312 4096 (leaf1312_8192 iv bk) (halves 5408 8192 (leaf5408_16384 iv bk) (halves 13600 16384 (leaf13600_32768 iv bk) (leaf29984_32768 iv bk)))) (halves 3360 4096 (leaf3360_8192 iv bk) (leaf7456_8192 iv bk)))) (leaf800_1024 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid001
