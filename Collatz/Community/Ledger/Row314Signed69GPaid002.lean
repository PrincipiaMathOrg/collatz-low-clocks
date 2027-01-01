import Collatz.Community.Ledger.Row314Signed69GOffers

namespace CollatzConjecture.Row314Signed69GPaid002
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
open Row314Signed69GPaidCore
open Row314Signed69GOffers

private def w6_32 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (6,32) 5 false
  let g := ticket (6,32) 5 true
  .leaf ⟨39,(7395979098271038368,36472996377170786403),[g x21,g x22,f x97,f x98,f x42,f x11,g x96,f x59],[]⟩
theorem leaf6_32 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 6 32 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w6_32 6 32 (by decide +kernel)

private def w14_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (14,256) 8 false
  .leaf ⟨42,(18578506716634201840,328256967394537077627),[f x23,f x72,f x43,f x59],[]⟩
theorem leaf14_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 14 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w14_256 14 256 (by decide +kernel)

private def w22_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (22,256) 8 false
  let g := ticket (22,256) 8 true
  .leaf ⟨42,(28836536947713485516,328256967394537077627),[f x99,f x100,g x101,f x43],[]⟩
theorem leaf22_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 22 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w22_256 22 256 (by decide +kernel)

private def w30_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (30,128) 7 false
  .leaf ⟨41,(234567403072756615151,984770902183611232881),[f x36,f x37,f x38,f x94,f x43,f x59],[]⟩
theorem leaf30_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 30 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w30_128 30 128 (by decide +kernel)

private def w46_64 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (46,64) 6 false
  let g := ticket (46,64) 6 true
  .leaf ⟨40,(715327531691416038521,984770902183611232881),[f x99,g x114,f x100,g x101,g x14,f x74,f x75,f x11,f x12],[]⟩
theorem leaf46_64 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 46 64 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w46_64 46 64 (by decide +kernel)

private def w54_64 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (54,64) 6 false
  let g := ticket (54,64) 6 true
  .leaf ⟨40,(93158210496040826959,109418989131512359209),[f x23,f x72,f x43,f x42,g x64],[]⟩
theorem leaf54_64 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 54 64 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w54_64 54 64 (by decide +kernel)

private def w62_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (62,256) 8 false
  let g := ticket (62,256) 8 true
  .leaf ⟨42,(26708896034369967965,109418989131512359209),[g x0,g x23,f x116,f x117,f x118,f x42,f x59],[]⟩
theorem leaf62_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 62 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w62_256 62 256 (by decide +kernel)

private def w78_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (78,128) 7 false
  let g := ticket (78,128) 7 true
  .leaf ⟨41,(603856491391610827481,984770902183611232881),[f x23,f x72,g x113,g x14,f x74,f x75,f x11,f x12],[]⟩
theorem leaf78_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 78 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w78_128 78 128 (by decide +kernel)

private def w86_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (86,512) 9 false
  let g := ticket (86,512) 9 true
  .leaf ⟨43,(499053504583564897153,2954312706550833698643),[f x99,f x100,g x101,f x43,f x104,f x84,f x85,g x105],[]⟩
theorem leaf86_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 86 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w86_512 86 512 (by decide +kernel)

private def w94_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (94,128) 7 false
  let g := ticket (94,128) 7 true
  .leaf ⟨41,(242317618054854077197,328256967394537077627),[g x0,g x24,g x25,g x115,f x43,f x59],[]⟩
theorem leaf94_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 94 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w94_128 94 128 (by decide +kernel)

private def w126_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (126,256) 8 false
  .leaf ⟨42,(162190929951744173302,328256967394537077627),[f x23,f x1,f x43,f x42,f x59],[]⟩
theorem leaf126_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 126 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w126_256 126 256 (by decide +kernel)

private def w142_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (142,256) 8 false
  let g := ticket (142,256) 8 true
  .leaf ⟨42,(548120971241708221961,984770902183611232881),[f x107,g x108,f x109,g x52,g x110,f x111,f x112,g x14,f x74,f x75,g x42],[]⟩
theorem leaf142_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 142 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w142_256 142 256 (by decide +kernel)

private def w150_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (150,256) 8 false
  let g := ticket (150,256) 8 true
  .leaf ⟨42,(578895061934946072989,984770902183611232881),[f x99,g x56,f x102,g x103,f x42,f x59],[]⟩
theorem leaf150_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 150 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w150_256 150 256 (by decide +kernel)

private def w190_256 : Row314RegisteredPathCover.Tree Slot :=
  let g := ticket (190,256) 8 true
  .leaf ⟨42,(244255171800378442709,328256967394537077627),[g x0,g x24,g x25,g x115],[]⟩
theorem leaf190_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 190 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w190_256 190 256 (by decide +kernel)

private def w214_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (214,256) 8 false
  .leaf ⟨42,(825087787480848881209,984770902183611232881),[f x23,f x88,f x89,f x59],[]⟩
theorem leaf214_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 214 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w214_256 214 256 (by decide +kernel)

private def w254_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (254,256) 8 false
  let g := ticket (254,256) 8 true
  .leaf ⟨42,(978958240947038136347,984770902183611232881),[g x0,f x1,g x94,f x42,f x59],[]⟩
theorem leaf254_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 254 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w254_256 254 256 (by decide +kernel)

private def w342_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (342,512) 9 false
  let g := ticket (342,512) 9 true
  .leaf ⟨43,(5928629573576945239424,8862938119652501095929),[f x99,g x56,f x14,g x31,g x32,f x33,f x106,f x59],[]⟩
theorem leaf342_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 342 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w342_512 342 512 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 6 8 :=
  halves 6 8 (halves 6 16 (leaf6_32 iv bk) (halves 22 32 (halves 22 64 (halves 22 128 (leaf22_256 iv bk) (leaf150_256 iv bk)) (halves 86 128 (halves 86 256 (leaf86_512 iv bk) (leaf342_512 iv bk)) (leaf214_256 iv bk))) (leaf54_64 iv bk))) (halves 14 16 (halves 14 32 (halves 14 64 (halves 14 128 (leaf14_256 iv bk) (leaf142_256 iv bk)) (leaf78_128 iv bk)) (leaf46_64 iv bk)) (halves 30 32 (halves 30 64 (leaf30_128 iv bk) (leaf94_128 iv bk)) (halves 62 64 (halves 62 128 (leaf62_256 iv bk) (leaf190_256 iv bk)) (halves 126 128 (leaf126_256 iv bk) (leaf254_256 iv bk)))))

#print axioms cover
end CollatzConjecture.Row314Signed69GPaid002
