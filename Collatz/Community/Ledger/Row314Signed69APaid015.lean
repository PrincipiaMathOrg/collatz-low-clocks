import Collatz.Community.Ledger.Row314Signed69AOffers

namespace CollatzConjecture.Row314Signed69APaid015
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

private def w112_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (112,1024) 10 false
  let g := ticket (112,1024) 10 true
  .leaf ⟨38,(443707759978690709,4052555153018976267),[g x48,f x49,g x50,f x60,g x59,g x58,f x65,g x66,f x130,g x131,f x188,g x17,g x114,g x630,g x70,g x28],[]⟩
theorem leaf112_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 112 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w112_1024 112 1024 (by decide +kernel)

private def w368_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (368,4096) 12 false
  let g := ticket (368,4096) 12 true
  .leaf ⟨40,(9833714200575684737,109418989131512359209),[g x48,f x49,g x50,f x60,g x59,g x58,f x18,g x583,f x279,g x278,f x120,g x121],[]⟩
theorem leaf368_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 368 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w368_4096 368 4096 (by decide +kernel)

private def w624_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (624,1024) 10 false
  let g := ticket (624,1024) 10 true
  .leaf ⟨38,(823328445496059614,1350851717672992089),[g x48,f x49,g x50,f x60,g x59,g x58,f x65,g x66,f x130,g x131,g x57],[]⟩
theorem leaf624_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 624 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w624_1024 624 1024 (by decide +kernel)

private def w880_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (880,4096) 12 false
  let g := ticket (880,4096) 12 true
  .leaf ⟨40,(2612343093557192182,12157665459056928801),[g x48,f x49,g x50,f x60,g x59,g x58,f x188,g x17,f x279,g x278,f x120,g x121],[]⟩
theorem leaf880_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 880 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w880_4096 880 4096 (by decide +kernel)

private def w1392_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1392,2048) 11 false
  let g := ticket (1392,2048) 11 true
  .leaf ⟨39,(8264102551878616564,12157665459056928801),[g x48,f x49,f x161,g x162,g x901,f x785,f x279,g x278,f x169,f x120,g x121],[]⟩
theorem leaf1392_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1392 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1392_2048 1392 2048 (by decide +kernel)

private def w1904_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1904,2048) 11 false
  let g := ticket (1904,2048) 11 true
  .leaf ⟨39,(3767839638880949588,4052555153018976267),[g x48,f x49,g x50,f x60,g x59,g x58,g x57],[]⟩
theorem leaf1904_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1904 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1904_2048 1904 2048 (by decide +kernel)

private def w2416_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2416,4096) 12 false
  let g := ticket (2416,4096) 12 true
  .leaf ⟨40,(21514402922110621447,36472996377170786403),[g x48,f x49,g x50,f x60,g x59,g x58,f x188,g x17,g x114,g x630,g x70,g x28],[]⟩
theorem leaf2416_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2416 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2416_4096 2416 4096 (by decide +kernel)

private def w2928_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2928,4096) 12 false
  let g := ticket (2928,4096) 12 true
  .leaf ⟨40,(26073527469256969748,36472996377170786403),[g x48,f x49,g x50,f x60,g x59,g x58,f x188,g x17,f x279,g x278,f x169,f x120,g x121],[]⟩
theorem leaf2928_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2928 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2928_4096 2928 4096 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 112 256 :=
  halves 112 256 (halves 112 512 (leaf112_1024 iv bk) (leaf624_1024 iv bk)) (halves 368 512 (halves 368 1024 (halves 368 2048 (leaf368_4096 iv bk) (leaf2416_4096 iv bk)) (leaf1392_2048 iv bk)) (halves 880 1024 (halves 880 2048 (leaf880_4096 iv bk) (leaf2928_4096 iv bk)) (leaf1904_2048 iv bk)))

#print axioms cover
end CollatzConjecture.Row314Signed69APaid015
