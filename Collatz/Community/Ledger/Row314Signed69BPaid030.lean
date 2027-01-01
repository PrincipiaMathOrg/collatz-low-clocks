import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid030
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

private def w11_64 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (11,64) 6 false
  let g := ticket (11,64) 6 true
  .leaf ⟨34,(26409450726278192,150094635296999121),[f x7,f x6,f x31,g x24,g x25,f x32,g x33,f x10,g x11],[]⟩
theorem leaf11_64 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 11 64 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w11_64 11 64 (by decide +kernel)

private def w27_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (27,256) 8 false
  let g := ticket (27,256) 8 true
  .leaf ⟨36,(15983277387631993,150094635296999121),[f x185,f x186,g x187,g x188,f x182,g x189,g x190,g x191,f x192,g x8,g x40],[]⟩
theorem leaf27_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 27 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w27_256 27 256 (by decide +kernel)

private def w43_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (43,128) 7 false
  let g := ticket (43,128) 7 true
  .leaf ⟨35,(16909461395796292,50031545098999707),[f x3,f x4,g x5,f x31,g x24,g x25,g x58,f x10,g x11],[]⟩
theorem leaf43_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 43 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w43_128 43 128 (by decide +kernel)

private def w59_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (59,512) 9 false
  let g := ticket (59,512) 9 true
  .leaf ⟨37,(469058941796717924,4052555153018976267),[g x119,f x120,f x479,g x480,g x481,g x130,g x129,g x128,f x482,g x191,f x483,g x24,f x74,g x69],[]⟩
theorem leaf59_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 59 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w59_512 59 512 (by decide +kernel)

private def w91_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (91,128) 7 false
  let g := ticket (91,128) 7 true
  .leaf ⟨35,(321041617271290640,450283905890997363),[g x59,g x48,f x60,f x61,f x62,g x63,f x64,g x65,g x40],[]⟩
theorem leaf91_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 91 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w91_128 91 128 (by decide +kernel)

private def w107_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (107,256) 8 false
  let g := ticket (107,256) 8 true
  .leaf ⟨36,(188663552753832656,450283905890997363),[g x109,g x110,f x111,f x112,f x113,g x114,f x115,f x116,g x117,g x118,f x194,g x193],[]⟩
theorem leaf107_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 107 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w107_256 107 256 (by decide +kernel)

private def w123_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (123,128) 7 false
  let g := ticket (123,128) 7 true
  .leaf ⟨35,(1300837781232119942,1350851717672992089),[g x109,g x110,f x111,f x112,f x113,g x114,f x115,f x116,g x117,g x118,f x55,f x32,g x33,f x10,g x11],[]⟩
theorem leaf123_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 123 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w123_128 123 128 (by decide +kernel)

private def w155_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (155,512) 9 false
  let g := ticket (155,512) 9 true
  .leaf ⟨37,(409637677662591992,1350851717672992089),[g x119,f x120,g x441,g x121,g x147,g x189,f x128,f x129,f x130,g x8,g x40],[]⟩
theorem leaf155_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 155 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w155_512 155 512 (by decide +kernel)

private def w187_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (187,512) 9 false
  let g := ticket (187,512) 9 true
  .leaf ⟨37,(494065910017153997,1350851717672992089),[f x94,f x95,f x169,f x75,f x76,f x77,f x528,f x529,f x530,g x531,f x532,f x26,f x533,g x534,g x535,g x536,g x537,g x24,g x25],[]⟩
theorem leaf187_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 187 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w187_512 187 512 (by decide +kernel)

private def w235_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (235,256) 8 false
  let g := ticket (235,256) 8 true
  .leaf ⟨36,(137935168566443779,150094635296999121),[f x94,f x95,f x169,f x75,f x76,f x77,f x68,g x67,g x66,f x362,f x363,g x364,g x365,f x366,f x367,f x368,g x369,g x370,f x371,f x372,f x7,f x6,f x31,g x8,g x40],[]⟩
theorem leaf235_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 235 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w235_256 235 256 (by decide +kernel)

private def w315_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (315,1024) 10 false
  let g := ticket (315,1024) 10 true
  .leaf ⟨38,(1247668259153103029,4052555153018976267),[f x3,f x4,f x55,g x58,f x683,g x684,f x10,g x11],[]⟩
theorem leaf315_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 315 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w315_1024 315 1024 (by decide +kernel)

private def w411_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (411,1024) 10 false
  let g := ticket (411,1024) 10 true
  .leaf ⟨38,(180843922749848006,450283905890997363),[g x119,f x120,g x441,g x121,g x147,g x189,f x532,f x26,g x358,f x361,g x739,g x740,g x741,f x742,g x743,g x744,g x745,g x8,f x40],[]⟩
theorem leaf411_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 411 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w411_1024 411 1024 (by decide +kernel)

private def w443_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (443,512) 9 false
  let g := ticket (443,512) 9 true
  .leaf ⟨37,(389830589617883347,450283905890997363),[g x59,g x48,f x60,f x61,f x62,g x63,f x64,g x65,f x8,g x24,g x25],[]⟩
theorem leaf443_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 443 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w443_512 443 512 (by decide +kernel)

private def w827_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (827,1024) 10 false
  let g := ticket (827,1024) 10 true
  .leaf ⟨38,(1091315278554197054,1350851717672992089),[g x119,f x120,f x479,g x480,g x481,g x130,g x129,g x128,g x24,g x25,g x58,f x683,g x684,f x10,g x11],[]⟩
theorem leaf827_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 827 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w827_1024 827 1024 (by decide +kernel)

private def w923_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (923,2048) 11 false
  let g := ticket (923,2048) 11 true
  .leaf ⟨39,(1826936440629060095,4052555153018976267),[f x185,f x186,g x187,g x883,f x890,f x273,f x272,f x271,f x396,f x55,g x687,g x891,f x455,f x58,f x25,f x24,g x8,g x40],[]⟩
theorem leaf923_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 923 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w923_2048 923 2048 (by decide +kernel)

private def w1947_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1947,2048) 11 false
  let g := ticket (1947,2048) 11 true
  .leaf ⟨39,(1284404672379516076,1350851717672992089),[g x119,f x120,g x441,g x121,g x8,g x40],[]⟩
theorem leaf1947_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1947 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1947_2048 1947 2048 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 11 16 :=
  halves 11 16 (halves 11 32 (leaf11_64 iv bk) (halves 43 64 (leaf43_128 iv bk) (halves 107 128 (leaf107_256 iv bk) (leaf235_256 iv bk)))) (halves 27 32 (halves 27 64 (halves 27 128 (leaf27_256 iv bk) (halves 155 256 (leaf155_512 iv bk) (halves 411 512 (leaf411_1024 iv bk) (halves 923 1024 (leaf923_2048 iv bk) (leaf1947_2048 iv bk))))) (leaf91_128 iv bk)) (halves 59 64 (halves 59 128 (halves 59 256 (leaf59_512 iv bk) (halves 315 512 (leaf315_1024 iv bk) (leaf827_1024 iv bk))) (halves 187 256 (leaf187_512 iv bk) (leaf443_512 iv bk))) (leaf123_128 iv bk)))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid030
