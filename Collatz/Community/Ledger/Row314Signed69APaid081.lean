import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid081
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

private def w1_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1,256) 8 false
  let g := ticket (1,256) 8 true
  .leaf ⟨36,(218129062165940,50031545098999707),[f x3,f x4,f x84,f x85,f x86,g x87,f x13,g x5,f x88,f x89,g x90,g x91],[]⟩
theorem leaf1_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1_256 1 256 (by decide +kernel)

private def w65_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (65,512) 9 false
  let g := ticket (65,512) 9 true
  .leaf ⟨37,(19089023005373800,150094635296999121),[f x29,g x309,f x44,f x45,f x46,f x96,g x118,f x72,g x71,g x310,g x311,g x312,g x20,f x88,g x13,f x89,g x90,g x91],[]⟩
theorem leaf65_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 65 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w65_512 65 512 (by decide +kernel)

private def w129_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (129,2048) 11 false
  let g := ticket (129,2048) 11 true
  .leaf ⟨39,(9462713104374673,150094635296999121),[f x29,g x309,f x44,f x45,f x46,f x20,f x312,f x311,f x310,f x89,f x90,g x91],[]⟩
theorem leaf129_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 129 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w129_2048 129 2048 (by decide +kernel)

private def w193_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (193,1024) 10 false
  let g := ticket (193,1024) 10 true
  .leaf ⟨38,(9435446971603930,50031545098999707),[f x9,f x10,f x11,f x12,g x13,f x89,g x90,g x91],[]⟩
theorem leaf193_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 193 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w193_1024 193 1024 (by decide +kernel)

private def w321_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (321,512) 9 false
  let g := ticket (321,512) 9 true
  .leaf ⟨37,(282409021961620082,450283905890997363),[f x29,f x136,f x44,f x45,f x46,f x117,g x116,g x115,g x247,g x248,f x88,f x89,g x90,g x91],[]⟩
theorem leaf321_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 321 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w321_512 321 512 (by decide +kernel)

private def w385_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (385,512) 9 false
  let g := ticket (385,512) 9 true
  .leaf ⟨37,(12544241118444250,16677181699666569),[f x3,f x4,f x84,g x128,f x171,g x172,f x89,g x90,g x91],[]⟩
theorem leaf385_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 385 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w385_512 385 512 (by decide +kernel)

private def w449_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (449,2048) 11 false
  let g := ticket (449,2048) 11 true
  .leaf ⟨39,(98744999608592356,450283905890997363),[f x151,g x1222,g x1223,g x440,g x1224,f x1225,g x988,g x987,f x356,g x355,f x300,f x1226,f x20,f x312,f x311,f x310,f x71,g x72,f x51,g x52,f x380,f x112,f x127,f x126,f x125,f x124,f x123,g x122,f x241,g x242,g x235,f x631,g x632,f x1227,f x1228,f x443,f x89,g x90,g x91],[]⟩
theorem leaf449_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 449 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w449_2048 449 2048 (by decide +kernel)

private def w641_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (641,1024) 10 false
  let g := ticket (641,1024) 10 true
  .leaf ⟨38,(31324247952416302,50031545098999707),[f x29,g x309,f x301,g x79,f x614,f x596,f x595,f x71,g x72,f x60,g x59,g x58,f x89,g x90,g x91],[]⟩
theorem leaf641_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 641 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w641_1024 641 1024 (by decide +kernel)

private def w705_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (705,1024) 10 false
  let g := ticket (705,1024) 10 true
  .leaf ⟨38,(103353658563311351,150094635296999121),[f x9,f x10,f x11,f x12,f x89,g x90,g x91],[]⟩
theorem leaf705_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 705 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w705_1024 705 1024 (by decide +kernel)

private def w961_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (961,2048) 11 false
  let g := ticket (961,2048) 11 true
  .leaf ⟨39,(211315976081341697,450283905890997363),[g x539,g x415,g x416,g x417,f x221,g x220,f x236,f x12,g x13,f x89,g x90,g x91],[]⟩
theorem leaf961_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 961 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w961_2048 961 2048 (by decide +kernel)

private def w1153_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1153,2048) 11 false
  let g := ticket (1153,2048) 11 true
  .leaf ⟨39,(253530092258622701,450283905890997363),[f x3,f x4,f x84,f x85,f x86,g x898,g x899,g x900,f x161,g x162,g x274],[]⟩
theorem leaf1153_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1153 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1153_2048 1153 2048 (by decide +kernel)

private def w1473_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1473,4096) 12 false
  let g := ticket (1473,4096) 12 true
  .leaf ⟨40,(1457491286493409670,4052555153018976267),[f x151,g x1222,g x1223,g x440,g x1224,f x1225,g x988,g x987,f x356,g x355,f x300,f x1226,f x20,f x312,f x311,f x310,f x71,g x72,f x51,g x52,f x380,f x112,f x127,g x126,f x125,f x124,f x123,g x122,g x275,g x1518,f x634,g x1116,g x1117,g x1519,g x1520,f x1521,g x271,g x272,g x13,f x89,g x90,g x91],[]⟩
theorem leaf1473_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1473 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1473_4096 1473 4096 (by decide +kernel)

private def w1985_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1985,2048) 11 false
  let g := ticket (1985,2048) 11 true
  .leaf ⟨39,(145485976342280126,150094635296999121),[f x3,f x4,g x190,f x634,g x584,g x271,g x272,g x13,f x89,g x90,g x91],[]⟩
theorem leaf1985_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1985 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1985_2048 1985 2048 (by decide +kernel)

private def w3521_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3521,4096) 12 false
  let g := ticket (3521,4096) 12 true
  .leaf ⟨40,(1161256287667632601,1350851717672992089),[f x151,g x1222,g x1223,g x440,g x1224,f x1225,g x988,g x987,f x356,g x355,f x300,f x1226,f x20,f x312,f x311,f x310,f x71,g x72,f x51,g x52,f x380,f x112,f x634,g x584,g x271,g x272,g x13,f x89,g x90,g x91],[]⟩
theorem leaf3521_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3521 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3521_4096 3521 4096 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1 64 :=
  halves 1 64 (halves 1 128 (leaf1_256 iv bk) (halves 129 256 (halves 129 512 (halves 129 1024 (leaf129_2048 iv bk) (leaf1153_2048 iv bk)) (leaf641_1024 iv bk)) (leaf385_512 iv bk))) (halves 65 128 (halves 65 256 (leaf65_512 iv bk) (leaf321_512 iv bk)) (halves 193 256 (halves 193 512 (leaf193_1024 iv bk) (leaf705_1024 iv bk)) (halves 449 512 (halves 449 1024 (leaf449_2048 iv bk) (halves 1473 2048 (leaf1473_4096 iv bk) (leaf3521_4096 iv bk))) (halves 961 1024 (leaf961_2048 iv bk) (leaf1985_2048 iv bk)))))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid081
