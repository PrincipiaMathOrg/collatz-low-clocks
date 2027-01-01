import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid003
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

private def w64_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (64,2048) 11 false
  let g := ticket (64,2048) 11 true
  .leaf ⟨39,(4698967355202337,150094635296999121),[g x48,f x49,f x938,g x939,g x13,f x211,g x214,g x219,f x586,f x18,g x114,g x630,g x70,g x28],[]⟩
theorem leaf64_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 64 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w64_2048 64 2048 (by decide +kernel)

private def w192_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (192,1024) 10 false
  let g := ticket (192,1024) 10 true
  .leaf ⟨38,(9386588040843188,50031545098999707),[f x71,g x72,f x30,g x31,f x32,f x33,g x110,f x25],[]⟩
theorem leaf192_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 192 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w192_1024 192 1024 (by decide +kernel)

private def w320_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (320,1024) 10 false
  let g := ticket (320,1024) 10 true
  .leaf ⟨38,(140764780603963363,450283905890997363),[f x71,g x72,f x44,f x45,f x46,f x21,f x22,f x23,g x24,g x110,f x209,f x208,f x203,g x202,f x65,g x66,f x130,g x131,f x6,g x82,g x83],[]⟩
theorem leaf320_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 320 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w320_1024 320 1024 (by decide +kernel)

private def w448_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (448,1024) 10 false
  let g := ticket (448,1024) 10 true
  .leaf ⟨38,(197050268840338034,450283905890997363),[f x71,g x72,f x30,g x31,f x32,f x33,g x110,f x25,g x70,f x516,g x28],[]⟩
theorem leaf448_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 448 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w448_1024 448 1024 (by decide +kernel)

private def w576_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (576,2048) 11 false
  let g := ticket (576,2048) 11 true
  .leaf ⟨39,(126667878538356352,450283905890997363),[f x71,g x72,f x44,f x45,f x46,f x21,f x22,f x23,g x24,f x943,f x944,f x945,g x946,g x178,g x1141,g x185,f x287,f x1113,f x765,g x398,f x162,g x161,f x6,g x82,g x83],[]⟩
theorem leaf576_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 576 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w576_2048 576 2048 (by decide +kernel)

private def w704_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (704,1024) 10 false
  let g := ticket (704,1024) 10 true
  .leaf ⟨38,(103207081771029125,150094635296999121),[f x71,g x72,f x14,g x257],[]⟩
theorem leaf704_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 704 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w704_1024 704 1024 (by decide +kernel)

private def w832_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (832,2048) 11 false
  let g := ticket (832,2048) 11 true
  .leaf ⟨39,(548860100324193067,1350851717672992089),[g x48,f x49,g x50,g x92,f x5,g x706,g x1021,g x442,f x304,g x980,g x979,g x139,g x446,g x444,g x1022,g x461,g x462],[]⟩
theorem leaf832_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 832 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w832_2048 832 2048 (by decide +kernel)

private def w960_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (960,1024) 10 false
  let g := ticket (960,1024) 10 true
  .leaf ⟨38,(140730740595278905,150094635296999121),[f x71,g x72,f x14,g x257,g x461,g x462],[]⟩
theorem leaf960_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 960 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w960_1024 960 1024 (by decide +kernel)

private def w1088_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1088,4096) 12 false
  let g := ticket (1088,4096) 12 true
  .leaf ⟨40,(358858282516658540,1350851717672992089),[g x48,f x49,f x938,g x939,g x13,f x1015,g x1014,g x1016,g x1021,f x18,g x114,g x28],[]⟩
theorem leaf1088_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1088 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1088_4096 1088 4096 (by decide +kernel)

private def w1600_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1600,4096) 12 false
  let g := ticket (1600,4096) 12 true
  .leaf ⟨40,(1583144241677347652,4052555153018976267),[f x71,g x72,f x44,f x45,f x46,f x21,f x22,f x23,g x24,f x943,f x944,f x945,g x946,g x178,g x1141,g x185,f x287,f x1113,f x765,g x398,f x279,g x278,f x488,g x169,g x468,g x121],[]⟩
theorem leaf1600_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1600 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1600_4096 1600 4096 (by decide +kernel)

private def w1856_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1856,2048) 11 false
  let g := ticket (1856,2048) 11 true
  .leaf ⟨39,(3672857877482067335,4052555153018976267),[f x71,g x72,f x44,f x45,f x46,f x21,f x22,f x23,g x24,g x110,f x25,g x82,g x83],[]⟩
theorem leaf1856_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1856 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1856_2048 1856 2048 (by decide +kernel)

private def w3136_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3136,8192) 13 false
  let g := ticket (3136,8192) 13 true
  .leaf ⟨41,(172380690225525764,450283905890997363),[f x71,g x72,f x44,f x45,f x46,f x21,f x22,f x23,g x24,g x110,f x25],[]⟩
theorem leaf3136_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3136 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3136_8192 3136 8192 (by decide +kernel)

private def w3648_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3648,4096) 12 false
  let g := ticket (3648,4096) 12 true
  .leaf ⟨40,(1203140606062278595,1350851717672992089),[f x71,g x72,f x44,f x45,f x46,f x21,f x22,f x23,g x24,f x943,f x944,f x945,g x946,g x178,g x1141,g x185,f x287,f x1113,f x765,g x398,f x279,g x278,f x488,g x696,g x697,g x698,g x82,g x83],[]⟩
theorem leaf3648_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3648 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3648_4096 3648 4096 (by decide +kernel)

private def w7232_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7232,8192) 13 false
  let g := ticket (7232,8192) 13 true
  .leaf ⟨41,(1192567929513073337,1350851717672992089),[g x48,f x49,f x938,g x939,g x13,f x1015,g x1014,g x1016,g x1021,f x6,g x82,g x83],[]⟩
theorem leaf7232_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7232 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7232_8192 7232 8192 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 64 128 :=
  halves 64 128 (halves 64 256 (halves 64 512 (halves 64 1024 (leaf64_2048 iv bk) (halves 1088 2048 (leaf1088_4096 iv bk) (halves 3136 4096 (leaf3136_8192 iv bk) (leaf7232_8192 iv bk)))) (halves 576 1024 (leaf576_2048 iv bk) (halves 1600 2048 (leaf1600_4096 iv bk) (leaf3648_4096 iv bk)))) (halves 320 512 (leaf320_1024 iv bk) (halves 832 1024 (leaf832_2048 iv bk) (leaf1856_2048 iv bk)))) (halves 192 256 (halves 192 512 (leaf192_1024 iv bk) (leaf704_1024 iv bk)) (halves 448 512 (leaf448_1024 iv bk) (leaf960_1024 iv bk)))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid003
