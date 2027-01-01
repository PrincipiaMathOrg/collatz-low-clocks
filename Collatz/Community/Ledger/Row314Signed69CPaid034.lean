import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid034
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

private def w5_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5,256) 8 false
  let g := ticket (5,256) 8 true
  .leaf ⟨41,(19892946346601023381,984770902183611232881),[g x0,f x9,f x1,g x2,g x3,g x4],[]⟩
theorem leaf5_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5_256 5 256 (by decide +kernel)

private def w37_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (37,128) 7 false
  let g := ticket (37,128) 7 true
  .leaf ⟨40,(285978618239104854982,984770902183611232881),[g x0,f x9,f x1,g x2,g x3,g x4],[]⟩
theorem leaf37_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 37 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w37_128 37 128 (by decide +kernel)

private def w69_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (69,512) 9 false
  let g := ticket (69,512) 9 true
  .leaf ⟨42,(133042835946251915801,984770902183611232881),[g x0,f x9,f x1,g x2,g x3,g x4],[]⟩
theorem leaf69_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 69 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w69_512 69 512 (by decide +kernel)

private def w101_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (101,1024) 10 false
  let g := ticket (101,1024) 10 true
  .leaf ⟨43,(875659577997274280351,8862938119652501095929),[f x5,g x6,f x8,f x83,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf101_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 101 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w101_1024 101 1024 (by decide +kernel)

private def w133_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (133,1024) 10 false
  let g := ticket (133,1024) 10 true
  .leaf ⟨43,(1152626394236414939599,8862938119652501095929),[f x5,g x3,g x4],[]⟩
theorem leaf133_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 133 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w133_1024 133 1024 (by decide +kernel)

private def w197_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (197,2048) 11 false
  let g := ticket (197,2048) 11 true
  .leaf ⟨44,(284426671119116043016,2954312706550833698643),[f x11,f x16,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf197_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 197 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w197_2048 197 2048 (by decide +kernel)

private def w229_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (229,256) 8 false
  let g := ticket (229,256) 8 true
  .leaf ⟨41,(7934107371815347669367,8862938119652501095929),[g x0,f x9,f x25,f x26,f x27,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf229_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 229 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w229_256 229 256 (by decide +kernel)

private def w325_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (325,512) 9 false
  let g := ticket (325,512) 9 true
  .leaf ⟨42,(208476095679352510747,328256967394537077627),[g x0,g x12,g x37,f x38,f x39,g x10,f x1,g x2,g x3,g x4],[]⟩
theorem leaf325_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 325 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w325_512 325 512 (by decide +kernel)

private def w357_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (357,512) 9 false
  let g := ticket (357,512) 9 true
  .leaf ⟨42,(6182788215820799108666,8862938119652501095929),[g x0,f x9,f x40,g x41,f x27,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf357_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 357 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w357_512 357 512 (by decide +kernel)

private def w389_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (389,2048) 11 false
  let g := ticket (389,2048) 11 true
  .leaf ⟨44,(1684180462074770106791,8862938119652501095929),[f x28,g x30,f x1,g x2,g x3,g x4],[]⟩
theorem leaf389_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 389 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w389_2048 389 2048 (by decide +kernel)

private def w453_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (453,512) 9 false
  let g := ticket (453,512) 9 true
  .leaf ⟨42,(2614863037751881021385,2954312706550833698643),[f x5,g x6,f x33,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf453_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 453 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w453_512 453 512 (by decide +kernel)

private def w613_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (613,1024) 10 false
  let g := ticket (613,1024) 10 true
  .leaf ⟨43,(1769042879274508276105,2954312706550833698643),[g x0,f x31,f x16,g x12,g x37,f x27,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf613_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 613 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w613_1024 613 1024 (by decide +kernel)

private def w645_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (645,1024) 10 false
  let g := ticket (645,1024) 10 true
  .leaf ⟨43,(16752286362187996462691,26588814358957503287787),[f x28,g x30,f x1,g x2,g x3,g x4],[]⟩
theorem leaf645_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 645 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w645_1024 645 1024 (by decide +kernel)

private def w709_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (709,1024) 10 false
  let g := ticket (709,1024) 10 true
  .leaf ⟨43,(682003231837882978451,984770902183611232881),[f x5,g x6,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf709_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 709 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w709_1024 709 1024 (by decide +kernel)

private def w901_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (901,2048) 11 false
  let g := ticket (901,2048) 11 true
  .leaf ⟨44,(3899914991987895380773,8862938119652501095929),[f x5,g x6,f x19,f x37,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf901_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 901 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w901_2048 901 2048 (by decide +kernel)

private def w1221_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1221,2048) 11 false
  let g := ticket (1221,2048) 11 true
  .leaf ⟨44,(5284749073183598677013,8862938119652501095929),[g x0,f x9,f x86],[]⟩
theorem leaf1221_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1221 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1221_2048 1221 2048 (by decide +kernel)

private def w1413_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1413,4096) 12 false
  let g := ticket (1413,4096) 12 true
  .leaf ⟨45,(3057824760950510327378,8862938119652501095929),[g x0,g x74,f x196,f x16,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf1413_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1413 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1413_4096 1413 4096 (by decide +kernel)

private def w1925_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1925,2048) 11 false
  let g := ticket (1925,2048) 11 true
  .leaf ⟨44,(24994152155442437786213,26588814358957503287787),[f x5,g x3,g x4],[]⟩
theorem leaf1925_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1925 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1925_2048 1925 2048 (by decide +kernel)

private def w3461_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3461,8192) 13 false
  let g := ticket (3461,8192) 13 true
  .leaf ⟨46,(1248215636796126812557,2954312706550833698643),[f x5,g x3,g x4],[]⟩
theorem leaf3461_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3461 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3461_8192 3461 8192 (by decide +kernel)

private def w7557_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7557,8192) 13 false
  let g := ticket (7557,8192) 13 true
  .leaf ⟨46,(8176115970214630985636,8862938119652501095929),[f x255,f x256,g x104,g x103,g x37,g x19,f x33,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf7557_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7557 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7557_8192 7557 8192 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5 32 :=
  halves 5 32 (halves 5 64 (halves 5 128 (leaf5_256 iv bk) (halves 133 256 (halves 133 512 (leaf133_1024 iv bk) (leaf645_1024 iv bk)) (halves 389 512 (halves 389 1024 (leaf389_2048 iv bk) (halves 1413 2048 (leaf1413_4096 iv bk) (halves 3461 4096 (leaf3461_8192 iv bk) (leaf7557_8192 iv bk)))) (halves 901 1024 (leaf901_2048 iv bk) (leaf1925_2048 iv bk))))) (halves 69 128 (halves 69 256 (leaf69_512 iv bk) (leaf325_512 iv bk)) (halves 197 256 (halves 197 512 (halves 197 1024 (leaf197_2048 iv bk) (leaf1221_2048 iv bk)) (leaf709_1024 iv bk)) (leaf453_512 iv bk)))) (halves 37 64 (leaf37_128 iv bk) (halves 101 128 (halves 101 256 (halves 101 512 (leaf101_1024 iv bk) (leaf613_1024 iv bk)) (leaf357_512 iv bk)) (leaf229_256 iv bk)))

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid034
