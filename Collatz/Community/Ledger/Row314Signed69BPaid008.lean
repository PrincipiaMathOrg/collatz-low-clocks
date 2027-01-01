import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid008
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

private def w68_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (68,512) 9 false
  let g := ticket (68,512) 9 true
  .leaf ⟨37,(60032806982875513,450283905890997363),[f x50,f x75,f x76,f x77,f x216,f x508,g x48,f x66,f x67,g x68,f x3,f x4,g x5,g x6,g x7,g x8,g x208],[]⟩
theorem leaf68_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 68 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w68_512 68 512 (by decide +kernel)

private def w196_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (196,512) 9 false
  let g := ticket (196,512) 9 true
  .leaf ⟨37,(172603783455624854,450283905890997363),[f x259,g x258,f x257,f x538,g x539,g x462,f x21,f x22,g x23,g x279,g x280,g x540,f x3,f x4,g x5,g x6,g x7,g x8,g x108],[]⟩
theorem leaf196_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 196 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w196_512 196 512 (by decide +kernel)

private def w324_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (324,2048) 11 false
  let g := ticket (324,2048) 11 true
  .leaf ⟨39,(213881069946280646,1350851717672992089),[f x50,f x75,f x76,f x77,f x216,f x508,g x48,f x66,f x67,g x68,f x3,f x4,g x5,g x6,g x7,g x24,g x25],[]⟩
theorem leaf324_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 324 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w324_2048 324 2048 (by decide +kernel)

private def w452_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (452,1024) 10 false
  let g := ticket (452,1024) 10 true
  .leaf ⟨38,(198872868200561768,450283905890997363),[f x259,g x258,f x257,f x538,g x539,g x462,f x21,f x22,g x23,g x279,g x280,g x540,f x3,f x4,g x5,g x6,g x7,f x140,g x321,f x193,g x194],[]⟩
theorem leaf452_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 452 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w452_1024 452 1024 (by decide +kernel)

private def w836_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (836,1024) 10 false
  let g := ticket (836,1024) 10 true
  .leaf ⟨38,(3309563996187172010,4052555153018976267),[f x50,f x75,f x76,f x77,f x216,f x508,g x48,f x66,f x67,g x68,f x3,f x4,g x5,g x6,g x7,g x8,g x108],[]⟩
theorem leaf836_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 836 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w836_1024 836 1024 (by decide +kernel)

private def w964_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (964,1024) 10 false
  let g := ticket (964,1024) 10 true
  .leaf ⟨38,(141338273715353483,150094635296999121),[f x259,g x258,f x257,f x538,g x539,g x462,f x21,f x22,g x23,g x279,g x280,g x540,f x60,f x61,f x62,g x63],[]⟩
theorem leaf964_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 964 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w964_1024 964 1024 (by decide +kernel)

private def w1348_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1348,2048) 11 false
  let g := ticket (1348,2048) 11 true
  .leaf ⟨39,(2667920786348330072,4052555153018976267),[f x50,f x75,f x76,f x77,f x216,f x508,g x48,f x66,f x67,g x68,f x3,f x4,g x5,g x6,g x7,g x144,g x145,f x37,f x936,f x937,f x938,g x123,g x40],[]⟩
theorem leaf1348_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1348 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1348_2048 1348 2048 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 68 128 :=
  halves 68 128 (halves 68 256 (leaf68_512 iv bk) (halves 324 512 (halves 324 1024 (leaf324_2048 iv bk) (leaf1348_2048 iv bk)) (leaf836_1024 iv bk))) (halves 196 256 (leaf196_512 iv bk) (halves 452 512 (leaf452_1024 iv bk) (leaf964_1024 iv bk)))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid008
