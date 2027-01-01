import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid018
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

private def w14_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (14,256) 8 false
  let g := ticket (14,256) 8 true
  .leaf ⟨36,(25083852566868769,450283905890997363),[g x119,f x120,g x121,f x23,g x22,g x21,f x20,g x19,f x18,f x17,f x16,g x15,g x24,g x25,g x207,g x253],[]⟩
theorem leaf14_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 14 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w14_256 14 256 (by decide +kernel)

private def w78_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (78,512) 9 false
  let g := ticket (78,512) 9 true
  .leaf ⟨37,(68827414519809055,450283905890997363),[g x119,f x120,g x121,f x23,g x22,g x21,f x20,g x19,f x18,f x17,f x16,g x15,g x506,f x75,f x76,f x77,f x3,g x176,g x179,g x273,f x55,g x166,f x137],[]⟩
theorem leaf78_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 78 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w78_512 78 512 (by decide +kernel)

private def w142_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (142,1024) 10 false
  let g := ticket (142,1024) 10 true
  .leaf ⟨38,(187669354134275588,1350851717672992089),[g x119,f x120,g x121,f x23,g x22,g x21,f x20,g x19,f x18,f x17,f x16,g x15,g x8],[]⟩
theorem leaf142_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 142 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w142_1024 142 1024 (by decide +kernel)

private def w206_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (206,256) 8 false
  let g := ticket (206,256) 8 true
  .leaf ⟨36,(120932260661705597,150094635296999121),[f x221,g x222,g x223,g x224,g x152,f x60,f x61,f x62,g x63,g x225,f x226,g x227,g x228,g x8],[]⟩
theorem leaf206_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 206 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w206_256 206 256 (by decide +kernel)

private def w334_512 : Row314RegisteredPathCover.Tree Slot :=
  let g := ticket (334,512) 9 true
  .leaf ⟨37,(881908102395923210,1350851717672992089),[g x24,g x25,g x207,g x253],[]⟩
theorem leaf334_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 334 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w334_512 334 512 (by decide +kernel)

private def w398_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (398,2048) 11 false
  let g := ticket (398,2048) 11 true
  .leaf ⟨39,(2364220275986356247,12157665459056928801),[g x119,f x120,g x121,f x23,g x22,g x21,f x20,g x19,f x18,f x17,f x16,g x15,f x51,f x54,g x53,f x338,g x337],[]⟩
theorem leaf398_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 398 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w398_2048 398 2048 (by decide +kernel)

private def w654_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (654,4096) 12 false
  let g := ticket (654,4096) 12 true
  .leaf ⟨40,(1941964229184236174,12157665459056928801),[g x119,f x120,g x121,f x23,f x22,g x21,f x20,g x19,f x18,f x17,f x16,g x15,g x24,g x25,f x996,g x212,f x213,g x214,f x123,g x40],[]⟩
theorem leaf654_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 654 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w654_4096 654 4096 (by decide +kernel)

private def w910_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (910,8192) 13 false
  let g := ticket (910,8192) 13 true
  .leaf ⟨41,(12158182441688824007,109418989131512359209),[g x119,f x120,g x121,f x23,g x22,g x21,f x20,g x19,f x18,f x17,f x16,g x15,g x8,f x485,g x1036,f x123,g x40],[]⟩
theorem leaf910_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 910 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w910_8192 910 8192 (by decide +kernel)

private def w1422_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1422,2048) 11 false
  let g := ticket (1422,2048) 11 true
  .leaf ⟨39,(2814351001838273549,4052555153018976267),[g x119,f x120,g x121,f x23,g x22,g x21,f x20,g x19,f x18,f x17,f x16,g x15,g x8],[]⟩
theorem leaf1422_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1422 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1422_2048 1422 2048 (by decide +kernel)

private def w1678_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1678,4096) 12 false
  let g := ticket (1678,4096) 12 true
  .leaf ⟨40,(4981380593948468374,12157665459056928801),[g x119,f x120,g x121,f x23,g x22,g x21,f x20,g x19,f x18,f x17,f x16,g x15,g x8,g x39,g x122,g x33,g x982,f x10,g x11],[]⟩
theorem leaf1678_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1678 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1678_4096 1678 4096 (by decide +kernel)

private def w1934_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1934,2048) 11 false
  let g := ticket (1934,2048) 11 true
  .leaf ⟨39,(34447408110837158543,36472996377170786403),[g x119,f x120,g x121,f x23,g x22,g x21,f x20,g x19,f x18,f x17,f x16,g x15,g x24,g x25,f x893,f x894,f x895,g x896],[]⟩
theorem leaf1934_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1934 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1934_2048 1934 2048 (by decide +kernel)

private def w2702_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2702,8192) 13 false
  let g := ticket (2702,8192) 13 true
  .leaf ⟨41,(1336799493118783429,4052555153018976267),[g x119,f x120,g x121,f x23,g x22,g x21,f x20,g x19,f x18,f x17,f x16,g x15,g x8,g x39,g x122,f x123,g x40],[]⟩
theorem leaf2702_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2702 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2702_8192 2702 8192 (by decide +kernel)

private def w2958_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2958,4096) 12 false
  let g := ticket (2958,4096) 12 true
  .leaf ⟨40,(8780651049903758624,12157665459056928801),[g x119,f x120,g x121,f x23,g x22,g x21,f x20,g x19,f x18,f x17,f x16,g x15,g x8],[]⟩
theorem leaf2958_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2958 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2958_4096 2958 4096 (by decide +kernel)

private def w3726_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3726,4096) 12 false
  let g := ticket (3726,4096) 12 true
  .leaf ⟨40,(33180639970430798324,36472996377170786403),[g x119,f x120,g x121,f x23,g x22,g x21,f x20,g x19,f x18,f x17,f x16,g x15,g x8,f x408,f x136,f x37,g x1008,f x1009,g x937,g x936,f x123,g x40],[]⟩
theorem leaf3726_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3726 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3726_4096 3726 4096 (by decide +kernel)

private def w5006_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5006,8192) 13 false
  let g := ticket (5006,8192) 13 true
  .leaf ⟨41,(22289225669148334537,36472996377170786403),[g x119,f x120,g x121,f x23,g x22,g x21,f x20,g x19,f x18,f x17,f x16,g x15,g x8,f x408,f x987,f x923,g x478,g x11],[]⟩
theorem leaf5006_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5006 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5006_8192 5006 8192 (by decide +kernel)

private def w6798_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (6798,8192) 13 false
  let g := ticket (6798,8192) 13 true
  .leaf ⟨41,(10089231208884814688,12157665459056928801),[g x119,f x120,g x121,f x23,g x22,g x21,f x20,g x19,f x18,f x17,f x16,g x15,f x228,f x227,g x226,f x225,f x63,g x62,g x61,g x60,f x860,f x909,g x1040,g x1041,f x123,g x40],[]⟩
theorem leaf6798_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 6798 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w6798_8192 6798 8192 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 14 64 :=
  halves 14 64 (halves 14 128 (leaf14_256 iv bk) (halves 142 256 (halves 142 512 (leaf142_1024 iv bk) (halves 654 1024 (halves 654 2048 (leaf654_4096 iv bk) (halves 2702 4096 (leaf2702_8192 iv bk) (leaf6798_8192 iv bk))) (halves 1678 2048 (leaf1678_4096 iv bk) (leaf3726_4096 iv bk)))) (halves 398 512 (halves 398 1024 (leaf398_2048 iv bk) (leaf1422_2048 iv bk)) (halves 910 1024 (halves 910 2048 (halves 910 4096 (leaf910_8192 iv bk) (leaf5006_8192 iv bk)) (leaf2958_4096 iv bk)) (leaf1934_2048 iv bk))))) (halves 78 128 (halves 78 256 (leaf78_512 iv bk) (leaf334_512 iv bk)) (leaf206_256 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid018
