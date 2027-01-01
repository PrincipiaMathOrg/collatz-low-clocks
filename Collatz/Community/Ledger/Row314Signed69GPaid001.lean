import Collatz.Community.Ledger.Row314Signed69GOffers

namespace CollatzConjecture.Row314Signed69GPaid001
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

private def w2_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2,128) 7 false
  let g := ticket (2,128) 7 true
  .leaf ⟨41,(19148768220091657958,984770902183611232881),[f x23,f x54,f x55,g x14,f x74,f x75,f x11,f x12],[]⟩
theorem leaf2_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2_128 2 128 (by decide +kernel)

private def w10_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (10,128) 7 false
  let g := ticket (10,128) 7 true
  .leaf ⟨41,(26898983202189120004,328256967394537077627),[g x0,f x54,f x55,f x43,f x11,f x59],[]⟩
theorem leaf10_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 10 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w10_128 10 128 (by decide +kernel)

private def w18_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (18,256) 8 false
  let g := ticket (18,256) 8 true
  .leaf ⟨42,(640103089468693779305,8862938119652501095929),[f x80,g x81,g x82,g x83,f x84,f x85],[]⟩
theorem leaf18_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 18 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w18_256 18 256 (by decide +kernel)

private def w26_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (26,1024) 10 false
  let g := ticket (26,1024) 10 true
  .leaf ⟨44,(2063407287842627486741,79766443076872509863361),[g x21,f x42,f x11,f x59],[]⟩
theorem leaf26_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 26 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w26_1024 26 1024 (by decide +kernel)

private def w34_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (34,128) 7 false
  let g := ticket (34,128) 7 true
  .leaf ⟨41,(29482388196221607353,109418989131512359209),[f x41,f x76,f x77,g x78,f x79],[]⟩
theorem leaf34_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 34 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w34_128 34 128 (by decide +kernel)

private def w42_64 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (42,64) 6 false
  let g := ticket (42,64) 6 true
  .leaf ⟨40,(653779350304940336465,984770902183611232881),[g x0,f x54,f x55,f x43,g x11,g x95],[]⟩
theorem leaf42_64 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 42 64 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w42_64 42 64 (by decide +kernel)

private def w50_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (50,512) 9 false
  let g := ticket (50,512) 9 true
  .leaf ⟨43,(97109464134736467572,984770902183611232881),[g x21,g x22,g x87,f x57,g x58,f x42,f x11,f x12],[]⟩
theorem leaf50_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 50 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w50_512 50 512 (by decide +kernel)

private def w58_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (58,128) 7 false
  let g := ticket (58,128) 7 true
  .leaf ⟨41,(1349958113776264717028,2954312706550833698643),[g x21,g x22,f x97,f x98,f x11,f x59],[]⟩
theorem leaf58_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 58 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w58_128 58 128 (by decide +kernel)

private def w66_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (66,256) 8 false
  let g := ticket (66,256) 8 true
  .leaf ⟨42,(85255703218649545733,328256967394537077627),[f x23,f x72,g x73,g x31,g x32,f x33],[]⟩
theorem leaf66_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 66 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w66_256 66 256 (by decide +kernel)

private def w74_256 : Row314RegisteredPathCover.Tree Slot :=
  let g := ticket (74,256) 8 true
  .leaf ⟨42,(859623601047559464680,2954312706550833698643),[g x21,g x22,g x43,g x14,g x61,g x34,g x35],[]⟩
theorem leaf74_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 74 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w74_256 74 256 (by decide +kernel)

private def w82_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (82,128) 7 false
  let g := ticket (82,128) 7 true
  .leaf ⟨41,(634630582084848678508,984770902183611232881),[g x21,g x22,f x86,f x42,f x11,f x12],[]⟩
theorem leaf82_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 82 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w82_128 82 128 (by decide +kernel)

private def w90_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (90,128) 7 false
  let g := ticket (90,128) 7 true
  .leaf ⟨41,(6265608871241919425066,8862938119652501095929),[g x21,f x11,g x96,f x59],[]⟩
theorem leaf90_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 90 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w90_128 90 128 (by decide +kernel)

private def w98_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (98,256) 8 false
  let g := ticket (98,256) 8 true
  .leaf ⟨42,(378863472428900041310,984770902183611232881),[f x23,f x54,f x55,f x43,g x61,g x34,g x35],[]⟩
theorem leaf98_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 98 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w98_256 98 256 (by decide +kernel)

private def w114_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (114,128) 7 false
  let g := ticket (114,128) 7 true
  .leaf ⟨41,(293607769210250495576,328256967394537077627),[f x23,f x54,f x55,g x94,f x57,g x58,f x42,f x11,f x12],[]⟩
theorem leaf114_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 114 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w114_128 114 128 (by decide +kernel)

private def w122_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (122,128) 7 false
  let g := ticket (122,128) 7 true
  .leaf ⟨41,(942371489017227188783,984770902183611232881),[g x0,f x54,f x55,f x43,g x96,f x59],[]⟩
theorem leaf122_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 122 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w122_128 122 128 (by decide +kernel)

private def w146_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (146,256) 8 false
  .leaf ⟨42,(1690524049764981442423,2954312706550833698643),[f x23,f x54,f x55,f x84,f x85],[]⟩
theorem leaf146_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 146 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w146_256 146 256 (by decide +kernel)

private def w154_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (154,256) 8 false
  let g := ticket (154,256) 8 true
  .leaf ⟨42,(1782846321844694995505,2954312706550833698643),[g x21,f x97,f x98,f x58,g x57],[]⟩
theorem leaf154_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 154 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w154_256 154 256 (by decide +kernel)

private def w178_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (178,512) 9 false
  .leaf ⟨43,(1029906569041917827377,2954312706550833698643),[f x23,f x54,f x55,f x88,f x89,f x11,f x12],[]⟩
theorem leaf178_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 178 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w178_512 178 512 (by decide +kernel)

private def w194_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (194,256) 8 false
  .leaf ⟨42,(748152560747754253640,984770902183611232881),[f x23,f x54,f x55,f x43,f x59],[]⟩
theorem leaf194_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 194 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w194_256 194 256 (by decide +kernel)

private def w202_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (202,512) 9 false
  let g := ticket (202,512) 9 true
  .leaf ⟨43,(1168389977161488157001,2954312706550833698643),[g x0,f x54,f x55,g x14,f x12],[]⟩
theorem leaf202_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 202 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w202_512 202 512 (by decide +kernel)

private def w226_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (226,256) 8 false
  let g := ticket (226,256) 8 true
  .leaf ⟨42,(290416307840235219250,328256967394537077627),[f x23,f x54,f x55,g x14,f x74,f x75,f x59],[]⟩
theorem leaf226_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 226 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w226_256 226 256 (by decide +kernel)

private def w282_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (282,512) 9 false
  let g := ticket (282,512) 9 true
  .leaf ⟨43,(4890004012680167767240,8862938119652501095929),[g x0,f x54,f x55,f x43,g x96,f x59],[]⟩
theorem leaf282_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 282 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w282_512 282 512 (by decide +kernel)

private def w306_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (306,512) 9 false
  let g := ticket (306,512) 9 true
  .leaf ⟨43,(1768484745679626252038,2954312706550833698643),[g x21,g x22,f x42,f x11,f x12],[]⟩
theorem leaf306_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 306 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w306_512 306 512 (by decide +kernel)

private def w434_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (434,512) 9 false
  let g := ticket (434,512) 9 true
  .leaf ⟨43,(7521188766952004030096,8862938119652501095929),[f x23,f x54,f x55,f x43,g x90,f x91,g x92,f x93,g x46],[]⟩
theorem leaf434_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 434 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w434_512 434 512 (by decide +kernel)

private def w458_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (458,512) 9 false
  let g := ticket (458,512) 9 true
  .leaf ⟨43,(881848776812301668774,984770902183611232881),[g x0,f x54,f x55,f x43],[]⟩
theorem leaf458_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 458 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w458_512 458 512 (by decide +kernel)

private def w538_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (538,1024) 10 false
  let g := ticket (538,1024) 10 true
  .leaf ⟨44,(13982209608759627472807,26588814358957503287787),[g x0,f x54,f x55,g x31,g x32,f x33,f x42,f x11,f x59],[]⟩
theorem leaf538_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 538 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w538_1024 538 1024 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2 8 :=
  halves 2 8 (halves 2 16 (halves 2 32 (halves 2 64 (leaf2_128 iv bk) (halves 66 128 (leaf66_256 iv bk) (leaf194_256 iv bk))) (halves 34 64 (leaf34_128 iv bk) (halves 98 128 (leaf98_256 iv bk) (leaf226_256 iv bk)))) (halves 18 32 (halves 18 64 (halves 18 128 (leaf18_256 iv bk) (leaf146_256 iv bk)) (leaf82_128 iv bk)) (halves 50 64 (halves 50 128 (halves 50 256 (leaf50_512 iv bk) (leaf306_512 iv bk)) (halves 178 256 (leaf178_512 iv bk) (leaf434_512 iv bk))) (leaf114_128 iv bk)))) (halves 10 16 (halves 10 32 (halves 10 64 (leaf10_128 iv bk) (halves 74 128 (leaf74_256 iv bk) (halves 202 256 (leaf202_512 iv bk) (leaf458_512 iv bk)))) (leaf42_64 iv bk)) (halves 26 32 (halves 26 64 (halves 26 128 (halves 26 256 (halves 26 512 (leaf26_1024 iv bk) (leaf538_1024 iv bk)) (leaf282_512 iv bk)) (leaf154_256 iv bk)) (leaf90_128 iv bk)) (halves 58 64 (leaf58_128 iv bk) (leaf122_128 iv bk))))

#print axioms cover
end CollatzConjecture.Row314Signed69GPaid001
