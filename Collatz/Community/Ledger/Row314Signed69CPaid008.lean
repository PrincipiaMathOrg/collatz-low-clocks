import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid008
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

private def w48_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (48,512) 9 false
  let g := ticket (48,512) 9 true
  .leaf ⟨42,(10294649101264137371,109418989131512359209),[f x5,g x6,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf48_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 48 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w48_512 48 512 (by decide +kernel)

private def w112_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (112,8192) 13 false
  let g := ticket (112,8192) 13 true
  .leaf ⟨46,(364075095404804580755,26588814358957503287787),[f x5,g x24,f x156,f x1,g x2,g x3,g x4],[]⟩
theorem leaf112_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 112 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w112_8192 112 8192 (by decide +kernel)

private def w176_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (176,2048) 11 false
  let g := ticket (176,2048) 11 true
  .leaf ⟨44,(1045816566226172977,12157665459056928801),[f x20,f x34,f x66,g x67,f x1,g x2,f x3,g x4],[]⟩
theorem leaf176_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 176 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w176_2048 176 2048 (by decide +kernel)

private def w240_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (240,256) 8 false
  let g := ticket (240,256) 8 true
  .leaf ⟨41,(34217846683720848049,36472996377170786403),[f x5,g x6,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf240_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 240 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w240_256 240 256 (by decide +kernel)

private def w304_1024 : Row314RegisteredPathCover.Tree Slot :=
  let g := ticket (304,1024) 10 true
  .leaf ⟨43,(32502071833510158488,109418989131512359209),[g x0,g x12],[]⟩
theorem leaf304_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 304 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w304_1024 304 1024 (by decide +kernel)

private def w368_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (368,512) 9 false
  let g := ticket (368,512) 9 true
  .leaf ⟨42,(78681517308459361876,109418989131512359209),[f x1,g x2,g x3,g x4],[]⟩
theorem leaf368_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 368 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w368_512 368 512 (by decide +kernel)

private def w432_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (432,1024) 10 false
  let g := ticket (432,1024) 10 true
  .leaf ⟨43,(15393148491649734463,36472996377170786403),[f x5,g x6,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf432_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 432 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w432_1024 432 1024 (by decide +kernel)

private def w624_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (624,2048) 11 false
  let g := ticket (624,2048) 11 true
  .leaf ⟨44,(300129776716984968332,984770902183611232881),[g x0,g x74,g x111,g x31,f x9,f x13],[]⟩
theorem leaf624_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 624 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w624_2048 624 2048 (by decide +kernel)

private def w688_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (688,8192) 13 false
  let g := ticket (688,8192) 13 true
  .leaf ⟨46,(3063924698242803883,36472996377170786403),[f x20,f x34,f x66,g x67,f x1,g x2,f x3,g x4],[]⟩
theorem leaf688_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 688 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w688_8192 688 8192 (by decide +kernel)

private def w816_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (816,4096) 12 false
  let g := ticket (816,4096) 12 true
  .leaf ⟨45,(7267630533272194841,36472996377170786403),[g x0,g x12,g x91,f x98,f x1,g x2,f x3,g x4],[]⟩
theorem leaf816_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 816 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w816_4096 816 4096 (by decide +kernel)

private def w944_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (944,1024) 10 false
  let g := ticket (944,1024) 10 true
  .leaf ⟨43,(100888940040705382994,109418989131512359209),[f x5,g x65,f x66,g x67,f x1,g x2,f x3,g x4],[]⟩
theorem leaf944_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 944 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w944_1024 944 1024 (by decide +kernel)

private def w1136_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1136,4096) 12 false
  let g := ticket (1136,4096) 12 true
  .leaf ⟨45,(273161251131443888276,984770902183611232881),[g x0,f x9,f x13],[]⟩
theorem leaf1136_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1136 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1136_4096 1136 4096 (by decide +kernel)

private def w1200_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1200,8192) 13 false
  let g := ticket (1200,8192) 13 true
  .leaf ⟨46,(16030460915447934100,109418989131512359209),[f x25,g x48,f x37,g x12,f x1,g x2,f x3,g x4],[]⟩
theorem leaf1200_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1200 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1200_8192 1200 8192 (by decide +kernel)

private def w1648_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1648,2048) 11 false
  let g := ticket (1648,2048) 11 true
  .leaf ⟨44,(264171742602930194924,328256967394537077627),[g x0,f x9,f x13],[]⟩
theorem leaf1648_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1648 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1648_2048 1648 2048 (by decide +kernel)

private def w1712_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1712,2048) 11 false
  let g := ticket (1712,2048) 11 true
  .leaf ⟨44,(91476590944669826201,109418989131512359209),[f x5,g x6,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf1712_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1712 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1712_2048 1712 2048 (by decide +kernel)

private def w1840_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1840,2048) 11 false
  let g := ticket (1840,2048) 11 true
  .leaf ⟨44,(98315277765389348651,109418989131512359209),[g x48,g x57,f x109,g x110,f x1,g x2,f x3,g x4],[]⟩
theorem leaf1840_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1840 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1840_2048 1840 2048 (by decide +kernel)

private def w2160_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2160,4096) 12 false
  let g := ticket (2160,4096) 12 true
  .leaf ⟨45,(1558061930032040089489,2954312706550833698643),[f x28,g x36,f x1,g x2,g x3,g x4],[]⟩
theorem leaf2160_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2160 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2160_4096 2160 4096 (by decide +kernel)

private def w2736_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2736,16384) 14 false
  let g := ticket (2736,16384) 14 true
  .leaf ⟨47,(164459346199229256533,984770902183611232881),[f x20,f x34,g x27,g x19,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf2736_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2736 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2736_16384 2736 16384 (by decide +kernel)

private def w2864_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2864,4096) 12 false
  let g := ticket (2864,4096) 12 true
  .leaf ⟨45,(76512386165572764128,109418989131512359209),[g x48,f x37,g x138,f x98,f x1,g x2,f x3,g x4],[]⟩
theorem leaf2864_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2864 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2864_4096 2864 4096 (by decide +kernel)

private def w3184_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3184,4096) 12 false
  let g := ticket (3184,4096) 12 true
  .leaf ⟨45,(2296640106669748514150,2954312706550833698643),[g x0,g x74,g x111,g x31,f x9,f x13],[]⟩
theorem leaf3184_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3184 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3184_4096 3184 4096 (by decide +kernel)

private def w3248_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3248,4096) 12 false
  let g := ticket (3248,4096) 12 true
  .leaf ⟨45,(28923472132217349268,36472996377170786403),[f x5,g x6,f x7,f x1,g x2,f x3,g x4],[]⟩
theorem leaf3248_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3248 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3248_4096 3248 4096 (by decide +kernel)

private def w4208_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4208,16384) 14 false
  let g := ticket (4208,16384) 14 true
  .leaf ⟨47,(2276413712480592704108,8862938119652501095929),[f x5,g x10,f x13],[]⟩
theorem leaf4208_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4208 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4208_16384 4208 16384 (by decide +kernel)

private def w4784_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (4784,8192) 13 false
  let g := ticket (4784,8192) 13 true
  .leaf ⟨46,(63901268660484591254,109418989131512359209),[g x0,f x9,g x205,f x206],[]⟩
theorem leaf4784_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 4784 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w4784_8192 4784 8192 (by decide +kernel)

private def w5296_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5296,16384) 14 false
  let g := ticket (5296,16384) 14 true
  .leaf ⟨47,(106109933221806170557,328256967394537077627),[f x177,g x91,f x98,f x1,g x2,f x3,g x4],[]⟩
theorem leaf5296_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5296 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5296_16384 5296 16384 (by decide +kernel)

private def w6832_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (6832,8192) 13 false
  let g := ticket (6832,8192) 13 true
  .leaf ⟨46,(91256015943362681056,109418989131512359209),[f x20,g x81,f x109,g x110,f x1,g x2,f x3,g x4],[]⟩
theorem leaf6832_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 6832 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w6832_8192 6832 8192 (by decide +kernel)

private def w10928_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (10928,32768) 15 false
  let g := ticket (10928,32768) 15 true
  .leaf ⟨48,(328422398645517436487,984770902183611232881),[g x0,f x9,g x205,f x206],[]⟩
theorem leaf10928_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 10928 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w10928_32768 10928 32768 (by decide +kernel)

private def w12400_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (12400,16384) 14 false
  let g := ticket (12400,16384) 14 true
  .leaf ⟨47,(20123648316920529756218,26588814358957503287787),[f x5,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf12400_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 12400 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w12400_16384 12400 16384 (by decide +kernel)

private def w13488_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (13488,16384) 14 false
  let g := ticket (13488,16384) 14 true
  .leaf ⟨47,(810715250757224128112,984770902183611232881),[f x177,f x144,g x91,f x98,f x1,g x2,f x3,g x4],[]⟩
theorem leaf13488_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 13488 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w13488_16384 13488 16384 (by decide +kernel)

private def w27312_32768 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (27312,32768) 15 false
  let g := ticket (27312,32768) 15 true
  .leaf ⟨48,(273602616579107684309,328256967394537077627),[f x20,f x34,g x27,f x38,f x39],[]⟩
theorem leaf27312_32768 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 27312 32768 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w27312_32768 27312 32768 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 48 64 :=
  halves 48 64 (halves 48 128 (halves 48 256 (leaf48_512 iv bk) (halves 304 512 (leaf304_1024 iv bk) (halves 816 1024 (halves 816 2048 (leaf816_4096 iv bk) (leaf2864_4096 iv bk)) (leaf1840_2048 iv bk)))) (halves 176 256 (halves 176 512 (halves 176 1024 (leaf176_2048 iv bk) (halves 1200 2048 (halves 1200 4096 (leaf1200_8192 iv bk) (halves 5296 8192 (leaf5296_16384 iv bk) (leaf13488_16384 iv bk))) (leaf3248_4096 iv bk))) (halves 688 1024 (halves 688 2048 (halves 688 4096 (leaf688_8192 iv bk) (leaf4784_8192 iv bk)) (halves 2736 4096 (halves 2736 8192 (leaf2736_16384 iv bk) (halves 10928 16384 (leaf10928_32768 iv bk) (leaf27312_32768 iv bk))) (leaf6832_8192 iv bk))) (leaf1712_2048 iv bk))) (halves 432 512 (leaf432_1024 iv bk) (leaf944_1024 iv bk)))) (halves 112 128 (halves 112 256 (halves 112 512 (halves 112 1024 (halves 112 2048 (halves 112 4096 (leaf112_8192 iv bk) (halves 4208 8192 (leaf4208_16384 iv bk) (leaf12400_16384 iv bk))) (leaf2160_4096 iv bk)) (halves 1136 2048 (leaf1136_4096 iv bk) (leaf3184_4096 iv bk))) (halves 624 1024 (leaf624_2048 iv bk) (leaf1648_2048 iv bk))) (leaf368_512 iv bk)) (leaf240_256 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid008
