import Collatz.Community.Ledger.Row314Signed69COffers

namespace CollatzConjecture.Row314Signed69CPaid012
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

private def w20_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (20,512) 9 false
  let g := ticket (20,512) 9 true
  .leaf ⟨42,(38797183198210997033,984770902183611232881),[f x5,f x21,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf20_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 20 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w20_512 20 512 (by decide +kernel)

private def w52_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (52,2048) 11 false
  let g := ticket (52,2048) 11 true
  .leaf ⟨44,(309707915384835491,12157665459056928801),[f x20,f x29,g x36,f x1,g x2,g x3,g x4],[]⟩
theorem leaf52_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 52 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w52_2048 52 2048 (by decide +kernel)

private def w84_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (84,256) 8 false
  let g := ticket (84,256) 8 true
  .leaf ⟨41,(35976343549147200254,109418989131512359209),[f x5,f x21,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf84_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 84 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w84_256 84 256 (by decide +kernel)

private def w116_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (116,512) 9 false
  let g := ticket (116,512) 9 true
  .leaf ⟨42,(24826858595293122578,109418989131512359209),[f x5,g x24,g x3,g x4],[]⟩
theorem leaf116_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 116 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w116_512 116 512 (by decide +kernel)

private def w148_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (148,1024) 10 false
  let g := ticket (148,1024) 10 true
  .leaf ⟨43,(15832772708006322514,109418989131512359209),[f x46,g x47,f x37,f x1,g x2,g x3,g x4],[]⟩
theorem leaf148_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 148 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w148_1024 148 1024 (by decide +kernel)

private def w180_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (180,256) 8 false
  let g := ticket (180,256) 8 true
  .leaf ⟨41,(25669488157821444986,36472996377170786403),[f x5,g x4],[]⟩
theorem leaf180_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 180 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w180_256 180 256 (by decide +kernel)

private def w212_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (212,512) 9 false
  let g := ticket (212,512) 9 true
  .leaf ⟨42,(15114306352483896643,36472996377170786403),[f x5,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf212_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 212 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w212_512 212 512 (by decide +kernel)

private def w244_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (244,512) 9 false
  let g := ticket (244,512) 9 true
  .leaf ⟨42,(52181605878171212380,109418989131512359209),[f x5,g x24,g x4],[]⟩
theorem leaf244_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 244 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w244_512 244 512 (by decide +kernel)

private def w276_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (276,2048) 11 false
  let g := ticket (276,2048) 11 true
  .leaf ⟨44,(398386975717512460106,2954312706550833698643),[f x46,g x47,f x27],[]⟩
theorem leaf276_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 276 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w276_2048 276 2048 (by decide +kernel)

private def w308_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (308,512) 9 false
  let g := ticket (308,512) 9 true
  .leaf ⟨42,(21952993173203419094,36472996377170786403),[f x5,g x6,f x8,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf308_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 308 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w308_512 308 512 (by decide +kernel)

private def w372_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (372,1024) 10 false
  let g := ticket (372,1024) 10 true
  .leaf ⟨43,(13256058860174883697,36472996377170786403),[f x5,g x24,g x4],[]⟩
theorem leaf372_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 372 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w372_1024 372 1024 (by decide +kernel)

private def w404_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (404,2048) 11 false
  let g := ticket (404,2048) 11 true
  .leaf ⟨44,(194343839958979855424,984770902183611232881),[f x46,g x47,f x37,f x1,g x2,g x3,g x4],[]⟩
theorem leaf404_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 404 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w404_2048 404 2048 (by decide +kernel)

private def w468_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (468,1024) 10 false
  let g := ticket (468,1024) 10 true
  .leaf ⟨43,(50026206811603934767,109418989131512359209),[f x5,g x6,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf468_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 468 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w468_1024 468 1024 (by decide +kernel)

private def w500_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (500,512) 9 false
  let g := ticket (500,512) 9 true
  .leaf ⟨42,(320673301331782175954,328256967394537077627),[f x5,g x4],[]⟩
theorem leaf500_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 500 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w500_512 500 512 (by decide +kernel)

private def w564_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (564,2048) 11 false
  let g := ticket (564,2048) 11 true
  .leaf ⟨44,(10047372840447203074,36472996377170786403),[f x5,g x6,f x8,g x4],[]⟩
theorem leaf564_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 564 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w564_2048 564 2048 (by decide +kernel)

private def w660_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (660,4096) 12 false
  let g := ticket (660,4096) 12 true
  .leaf ⟨45,(52906700455321876589,328256967394537077627),[f x46,g x47,f x37,f x9,f x101,g x102,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf660_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 660 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w660_4096 660 4096 (by decide +kernel)

private def w788_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (788,1024) 10 false
  let g := ticket (788,1024) 10 true
  .leaf ⟨43,(252658922745604641059,328256967394537077627),[f x5,g x4],[]⟩
theorem leaf788_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 788 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w788_1024 788 1024 (by decide +kernel)

private def w884_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (884,1024) 10 false
  let g := ticket (884,1024) 10 true
  .leaf ⟨43,(94477671146280830696,109418989131512359209),[f x5,g x4],[]⟩
theorem leaf884_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 884 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w884_1024 884 1024 (by decide +kernel)

private def w916_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (916,2048) 11 false
  let g := ticket (916,2048) 11 true
  .leaf ⟨44,(440536565504882663644,984770902183611232881),[f x46,g x47,g x19,f x33],[]⟩
theorem leaf916_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 916 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w916_2048 916 2048 (by decide +kernel)

private def w980_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (980,1024) 10 false
  let g := ticket (980,1024) 10 true
  .leaf ⟨43,(314207104132080343115,328256967394537077627),[f x46,g x47,f x18,f x12],[]⟩
theorem leaf980_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 980 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w980_1024 980 1024 (by decide +kernel)

private def w1076_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1076,4096) 12 false
  let g := ticket (1076,4096) 12 true
  .leaf ⟨45,(28748432902109849513,109418989131512359209),[f x5,g x6,f x8,g x4],[]⟩
theorem leaf1076_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1076 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1076_4096 1076 4096 (by decide +kernel)

private def w1300_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1300,2048) 11 false
  let g := ticket (1300,2048) 11 true
  .leaf ⟨44,(625181109664309769809,984770902183611232881),[f x1,g x2,g x3,g x4],[]⟩
theorem leaf1300_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1300 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1300_2048 1300 2048 (by decide +kernel)

private def w1428_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1428,4096) 12 false
  let g := ticket (1428,4096) 12 true
  .leaf ⟨45,(114454881841797578644,328256967394537077627),[f x5,g x6,f x82,g x35,f x1,g x2,g x3,g x4],[]⟩
theorem leaf1428_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1428 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1428_4096 1428 4096 (by decide +kernel)

private def w1588_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1588,4096) 12 false
  let g := ticket (1588,4096) 12 true
  .leaf ⟨45,(127277419630646683241,328256967394537077627),[f x5,g x6,f x8,g x36,f x1,g x2,g x3,g x4],[]⟩
theorem leaf1588_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1588 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1588_4096 1588 4096 (by decide +kernel)

private def w1684_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1684,2048) 11 false
  let g := ticket (1684,2048) 11 true
  .leaf ⟨44,(809825653823736875975,984770902183611232881),[f x46,g x47,f x37,f x9,f x13],[]⟩
theorem leaf1684_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1684 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1684_2048 1684 2048 (by decide +kernel)

private def w1940_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1940,4096) 12 false
  let g := ticket (1940,4096) 12 true
  .leaf ⟨45,(1399383024895032420127,2954312706550833698643),[f x5,g x6,g x23,g x4],[]⟩
theorem leaf1940_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1940 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1940_4096 1940 4096 (by decide +kernel)

private def w2708_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2708,4096) 12 false
  let g := ticket (2708,4096) 12 true
  .leaf ⟨45,(651105552457771246208,984770902183611232881),[f x46,g x47,f x37,f x132,g x133,g x68],[]⟩
theorem leaf2708_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2708 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2708_4096 2708 4096 (by decide +kernel)

private def w3124_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3124,4096) 12 false
  let g := ticket (3124,4096) 12 true
  .leaf ⟨45,(27819309155955343039,36472996377170786403),[f x5,g x24,g x3,g x4],[]⟩
theorem leaf3124_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3124 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3124_4096 3124 4096 (by decide +kernel)

private def w3476_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3476,4096) 12 false
  let g := ticket (3476,4096) 12 true
  .leaf ⟨45,(835750096617198352373,984770902183611232881),[f x5,f x21,f x7,f x1,g x2,g x3,g x4],[]⟩
theorem leaf3476_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3476 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3476_4096 3476 4096 (by decide +kernel)

private def w3636_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3636,4096) 12 false
  let g := ticket (3636,4096) 12 true
  .leaf ⟨45,(97135301109305074018,109418989131512359209),[f x5,g x24,g x22,g x4],[]⟩
theorem leaf3636_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3636 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3636_4096 3636 4096 (by decide +kernel)

private def w3988_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3988,4096) 12 false
  let g := ticket (3988,4096) 12 true
  .leaf ⟨45,(8629618134511347808346,8862938119652501095929),[f x46,g x47,f x37,f x1,g x2,g x3,g x4],[]⟩
theorem leaf3988_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3988 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3988_4096 3988 4096 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 20 32 :=
  halves 20 32 (halves 20 64 (halves 20 128 (halves 20 256 (leaf20_512 iv bk) (halves 276 512 (halves 276 1024 (leaf276_2048 iv bk) (leaf1300_2048 iv bk)) (leaf788_1024 iv bk))) (halves 148 256 (halves 148 512 (leaf148_1024 iv bk) (halves 660 1024 (halves 660 2048 (leaf660_4096 iv bk) (leaf2708_4096 iv bk)) (leaf1684_2048 iv bk))) (halves 404 512 (halves 404 1024 (leaf404_2048 iv bk) (halves 1428 2048 (leaf1428_4096 iv bk) (leaf3476_4096 iv bk))) (halves 916 1024 (leaf916_2048 iv bk) (halves 1940 2048 (leaf1940_4096 iv bk) (leaf3988_4096 iv bk)))))) (halves 84 128 (leaf84_256 iv bk) (halves 212 256 (leaf212_512 iv bk) (halves 468 512 (leaf468_1024 iv bk) (leaf980_1024 iv bk))))) (halves 52 64 (halves 52 128 (halves 52 256 (halves 52 512 (halves 52 1024 (leaf52_2048 iv bk) (halves 1076 2048 (leaf1076_4096 iv bk) (leaf3124_4096 iv bk))) (halves 564 1024 (leaf564_2048 iv bk) (halves 1588 2048 (leaf1588_4096 iv bk) (leaf3636_4096 iv bk)))) (leaf308_512 iv bk)) (leaf180_256 iv bk)) (halves 116 128 (halves 116 256 (leaf116_512 iv bk) (halves 372 512 (leaf372_1024 iv bk) (leaf884_1024 iv bk))) (halves 244 256 (leaf244_512 iv bk) (leaf500_512 iv bk))))

#print axioms cover
end CollatzConjecture.Row314Signed69CPaid012
