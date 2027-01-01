import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid010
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

private def w20_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (20,256) 8 false
  let g := ticket (20,256) 8 true
  .leaf ⟨36,(35637381611189020,450283905890997363),[f x134,g x254,f x255,g x256,f x15,g x16,g x17,g x18,f x19,g x20,g x257,f x258,g x259,g x24,g x74,g x69],[]⟩
theorem leaf20_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 20 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w20_256 20 256 (by decide +kernel)

private def w52_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (52,512) 9 false
  let g := ticket (52,512) 9 true
  .leaf ⟨37,(413652914314036607,4052555153018976267),[f x50,g x169,g x95,g x94,g x36,g x35,f x34,g x48,f x203,g x204,g x24,g x74,g x69],[]⟩
theorem leaf52_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 52 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w52_512 52 512 (by decide +kernel)

private def w84_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (84,256) 8 false
  let g := ticket (84,256) 8 true
  .leaf ⟨36,(148208358083938361,450283905890997363),[f x50,g x169,g x95,g x94,g x373,f x374,g x375,g x376,g x377,g x311,g x378,g x379,g x36,g x35,f x34,g x48,g x380,f x381,f x89,f x140,f x269,g x5,g x6,g x7,g x8,g x9],[]⟩
theorem leaf84_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 84 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w84_256 84 256 (by decide +kernel)

private def w116_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (116,256) 8 false
  let g := ticket (116,256) 8 true
  .leaf ⟨36,(204493846320313031,450283905890997363),[f x50,g x169,g x95,g x94,g x36,g x35,f x34,g x48,f x203,g x204,g x8,g x9],[]⟩
theorem leaf116_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 116 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w116_256 116 256 (by decide +kernel)

private def w148_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (148,256) 8 false
  let g := ticket (148,256) 8 true
  .leaf ⟨36,(782338003670063105,1350851717672992089),[f x134,g x254,f x255,g x256,f x15,g x16,g x17,g x18,f x19,g x20,g x257,f x258,g x259,g x8,g x9,f x321,f x37,g x123,g x40],[]⟩
theorem leaf148_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 148 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w148_256 148 256 (by decide +kernel)

private def w180_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (180,256) 8 false
  let g := ticket (180,256) 8 true
  .leaf ⟨36,(2853583405137561347,4052555153018976267),[f x50,g x169,g x95,g x94,g x36,g x35,f x34,f x294,f x295,f x296,g x297,f x298,f x299,f x300,g x301,g x24,g x74,g x69],[]⟩
theorem leaf180_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 180 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w180_256 180 256 (by decide +kernel)

private def w212_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (212,512) 9 false
  let g := ticket (212,512) 9 true
  .leaf ⟨37,(62225051838239507,150094635296999121),[f x50,g x169,g x95,g x94,f x496,g x497,g x241,g x498,f x3,f x4,g x5,g x6,g x7,g x8,g x9],[]⟩
theorem leaf212_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 212 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w212_512 212 512 (by decide +kernel)

private def w244_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (244,1024) 10 false
  let g := ticket (244,1024) 10 true
  .leaf ⟨38,(966680548348076354,4052555153018976267),[g x676,g x472,g x693,g x152,f x89,g x31,g x6,g x7,g x24,f x10,g x11],[]⟩
theorem leaf244_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 244 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w244_1024 244 1024 (by decide +kernel)

private def w308_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (308,512) 9 false
  let g := ticket (308,512) 9 true
  .leaf ⟨37,(813310163607841580,1350851717672992089),[f x259,g x258,f x257,g x136,f x9,f x8,g x24,g x74,g x69],[]⟩
theorem leaf308_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 308 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w308_512 308 512 (by decide +kernel)

private def w468_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (468,512) 9 false
  let g := ticket (468,512) 9 true
  .leaf ⟨37,(411817108460217203,450283905890997363),[f x50,f x255,g x256,f x15,g x16,g x17,g x18,f x19,g x20,g x257,f x258,g x259,g x8,g x9],[]⟩
theorem leaf468_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 468 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w468_512 468 512 (by decide +kernel)

private def w500_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (500,1024) 10 false
  let g := ticket (500,1024) 10 true
  .leaf ⟨38,(5939458009808461262,12157665459056928801),[f x259,g x258,f x257,g x152,f x89,g x31,g x6,g x7,g x24,g x74,g x123,g x40],[]⟩
theorem leaf500_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 500 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w500_1024 500 1024 (by decide +kernel)

private def w756_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (756,2048) 11 false
  let g := ticket (756,2048) 11 true
  .leaf ⟨39,(1496479062428782244,4052555153018976267),[g x676,g x472,g x693,g x152,f x89,g x31,g x6,g x7,g x8,g x9,f x136,g x389,g x390,g x201,g x202,g x123,g x40],[]⟩
theorem leaf756_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 756 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w756_2048 756 2048 (by decide +kernel)

private def w1012_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1012,1024) 10 false
  let g := ticket (1012,1024) 10 true
  .leaf ⟨38,(4006096913112308554,4052555153018976267),[f x259,g x258,f x257,g x152,f x89,g x31,g x6,g x7,f x51,f x699,f x53,g x54],[]⟩
theorem leaf1012_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1012 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1012_1024 1012 1024 (by decide +kernel)

private def w1780_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1780,2048) 11 false
  let g := ticket (1780,2048) 11 true
  .leaf ⟨39,(1174252212979423459,1350851717672992089),[g x676,g x472,g x693,g x152,f x89,g x31,g x6,g x7,g x24,g x74,g x123,g x40],[]⟩
theorem leaf1780_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1780 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1780_2048 1780 2048 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 20 32 :=
  halves 20 32 (halves 20 64 (halves 20 128 (leaf20_256 iv bk) (leaf148_256 iv bk)) (halves 84 128 (leaf84_256 iv bk) (halves 212 256 (leaf212_512 iv bk) (leaf468_512 iv bk)))) (halves 52 64 (halves 52 128 (halves 52 256 (leaf52_512 iv bk) (leaf308_512 iv bk)) (leaf180_256 iv bk)) (halves 116 128 (leaf116_256 iv bk) (halves 244 256 (halves 244 512 (leaf244_1024 iv bk) (halves 756 1024 (leaf756_2048 iv bk) (leaf1780_2048 iv bk))) (halves 500 512 (leaf500_1024 iv bk) (leaf1012_1024 iv bk)))))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid010
