import Collatz.Community.Ledger.Row314Signed69BOffers

namespace CollatzConjecture.Row314Signed69BPaid016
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

private def w26_256 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (26,256) 8 false
  let g := ticket (26,256) 8 true
  .leaf ⟨36,(415718195899583432,4052555153018976267),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x74,f x183,f x184,g x108],[]⟩
theorem leaf26_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 26 256 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w26_256 26 256 (by decide +kernel)

private def w58_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (58,128) 7 false
  let g := ticket (58,128) 7 true
  .leaf ⟨35,(204952797783767881,450283905890997363),[g x34,f x35,f x36,g x24,g x25],[]⟩
theorem leaf58_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 58 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w58_128 58 128 (by decide +kernel)

private def w90_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (90,512) 9 false
  let g := ticket (90,512) 9 true
  .leaf ⟨37,(2143285476231491248,12157665459056928801),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x74,f x183,g x11],[]⟩
theorem leaf90_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 90 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w90_512 90 512 (by decide +kernel)

private def w122_128 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (122,128) 7 false
  let g := ticket (122,128) 7 true
  .leaf ⟨35,(1290284252187799688,1350851717672992089),[g x34,f x35,f x36,f x85,f x86,g x87,g x88,f x77,f x89,g x90,g x24,g x25],[]⟩
theorem leaf122_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 122 128 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w122_128 122 128 (by decide +kernel)

private def w154_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (154,4096) 12 false
  let g := ticket (154,4096) 12 true
  .leaf ⟨40,(4120867865940308270,109418989131512359209),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x25,f x987,g x408,g x11],[]⟩
theorem leaf154_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 154 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w154_4096 154 4096 (by decide +kernel)

private def w218_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (218,1024) 10 false
  let g := ticket (218,1024) 10 true
  .leaf ⟨38,(863783640165953908,4052555153018976267),[g x48,f x540,f x27,g x28,f x675,f x26,g x136],[]⟩
theorem leaf218_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 218 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w218_1024 218 1024 (by decide +kernel)

private def w346_512 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (346,512) 9 false
  let g := ticket (346,512) 9 true
  .leaf ⟨37,(24666354617279866946,36472996377170786403),[g x48,f x60,f x61,f x62,g x63,f x8,g x136,f x432,f x433,f x137],[]⟩
theorem leaf346_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 346 512 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w346_512 346 512 (by decide +kernel)

private def w410_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (410,4096) 12 false
  let g := ticket (410,4096) 12 true
  .leaf ⟨40,(405909432839252990,4052555153018976267),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x25],[]⟩
theorem leaf410_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 410 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w410_4096 410 4096 (by decide +kernel)

private def w474_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (474,1024) 10 false
  let g := ticket (474,1024) 10 true
  .leaf ⟨38,(16892301855786281774,36472996377170786403),[f x48,f x60,f x61,f x62,g x63,f x8,g x136,f x33,g x11],[]⟩
theorem leaf474_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 474 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w474_1024 474 1024 (by decide +kernel)

private def w666_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (666,4096) 12 false
  let g := ticket (666,4096) 12 true
  .leaf ⟨40,(1977582389708817019,12157665459056928801),[g x48,f x60,f x61,f x62,g x63,f x8,g x308,f x307,g x306,f x147,f x192,f x752,f x751,g x129,g x128,g x136,f x432,f x433,g x1004,f x1005,g x1006,g x1007],[]⟩
theorem leaf666_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 666 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w666_4096 666 4096 (by decide +kernel)

private def w730_1024 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (730,1024) 10 false
  let g := ticket (730,1024) 10 true
  .leaf ⟨38,(8670183650026326125,12157665459056928801),[g x34,f x35,f x36,f x85,f x86,g x87,g x88,g x136],[]⟩
theorem leaf730_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 730 1024 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w730_1024 730 1024 (by decide +kernel)

private def w922_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (922,2048) 11 false
  let g := ticket (922,2048) 11 true
  .leaf ⟨39,(1824957653933250046,4052555153018976267),[g x48,g x2,g x837,g x340,g x150,f x37,f x838,f x839,g x40],[]⟩
theorem leaf922_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 922 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w922_2048 922 2048 (by decide +kernel)

private def w986_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (986,16384) 14 false
  let g := ticket (986,16384) 14 true
  .leaf ⟨42,(2195550002773229686,36472996377170786403),[f x48,f x60,f x61,f x62,g x63,f x8,g x24,g x25,f x9,g x40],[]⟩
theorem leaf986_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 986 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w986_16384 986 16384 (by decide +kernel)

private def w1178_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1178,2048) 11 false
  let g := ticket (1178,2048) 11 true
  .leaf ⟨39,(6994581144181866238,12157665459056928801),[g x48,f x60,f x61,f x62,g x63,f x8,g x308,f x307,g x306,f x147,f x192,f x752,f x751,g x129,g x128,g x136,f x432,f x433,f x33,g x11],[]⟩
theorem leaf1178_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1178 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1178_2048 1178 2048 (by decide +kernel)

private def w1434_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1434,4096) 12 false
  let g := ticket (1434,4096) 12 true
  .leaf ⟨40,(4257144663281991170,12157665459056928801),[g x48,f x60,f x61,f x62,g x63,f x8,f x90,f x140,f x194,g x193,f x440],[]⟩
theorem leaf1434_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1434 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1434_4096 1434 4096 (by decide +kernel)

private def w1690_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1690,8192) 13 false
  let g := ticket (1690,8192) 13 true
  .leaf ⟨41,(2508499377236524610,12157665459056928801),[g x48,f x60,f x61,f x62,g x63,f x8,f x90,f x140,f x194,g x193,f x703],[]⟩
theorem leaf1690_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1690 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1690_8192 1690 8192 (by decide +kernel)

private def w1946_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (1946,4096) 12 false
  let g := ticket (1946,4096) 12 true
  .leaf ⟨40,(17330558536992321809,36472996377170786403),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x25,f x986,g x40],[]⟩
theorem leaf1946_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 1946 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w1946_4096 1946 4096 (by decide +kernel)

private def w2010_2048 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2010,2048) 11 false
  let g := ticket (2010,2048) 11 true
  .leaf ⟨39,(11933632736923743563,12157665459056928801),[f x48,f x789,f x845,g x846,g x847,f x848,g x849,g x136,f x184,g x108],[]⟩
theorem leaf2010_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2010 2048 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2010_2048 2010 2048 (by decide +kernel)

private def w2202_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2202,4096) 12 false
  let g := ticket (2202,4096) 12 true
  .leaf ⟨40,(19610120810565495958,36472996377170786403),[g x48,f x60,f x61,f x62,g x63,f x8,g x308,f x307,g x306,f x147,f x192,f x752,f x751,g x129,g x128,g x136,f x432,f x433,g x96,f x420,g x419,g x40],[]⟩
theorem leaf2202_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2202 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2202_4096 2202 4096 (by decide +kernel)

private def w2458_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2458,4096) 12 false
  let g := ticket (2458,4096) 12 true
  .leaf ⟨40,(810729003116247041,1350851717672992089),[g x48,f x860,g x980,g x981,f x910],[]⟩
theorem leaf2458_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2458 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2458_4096 2458 4096 (by decide +kernel)

private def w2714_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (2714,4096) 12 false
  let g := ticket (2714,4096) 12 true
  .leaf ⟨40,(24169245357711844259,36472996377170786403),[g x48,f x60,f x61,f x62,g x63,f x8,f x90,f x140,f x194,g x193,f x703,g x96,f x420,g x419,g x40],[]⟩
theorem leaf2714_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 2714 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w2714_4096 2714 4096 (by decide +kernel)

private def w3034_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3034,8192) 13 false
  let g := ticket (3034,8192) 13 true
  .leaf ⟨41,(121584141898552403756,328256967394537077627),[f x48,f x60,f x61,f x62,g x63,g x1026,g x136,f x432,f x433,f x137],[]⟩
theorem leaf3034_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3034 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3034_8192 3034 8192 (by decide +kernel)

private def w3482_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3482,4096) 12 false
  let g := ticket (3482,4096) 12 true
  .leaf ⟨40,(3445325797603485190,4052555153018976267),[g x48,g x2,g x837,g x340,g x150,f x37,f x838,f x839,g x40],[]⟩
theorem leaf3482_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3482 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3482_4096 3482 4096 (by decide +kernel)

private def w3738_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3738,8192) 13 false
  let g := ticket (3738,8192) 13 true
  .leaf ⟨41,(5547915742000756810,12157665459056928801),[g x48,f x60,f x61,f x62,g x63,g x215,g x123,g x40],[]⟩
theorem leaf3738_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3738 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3738_8192 3738 8192 (by decide +kernel)

private def w3994_4096 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (3994,4096) 12 false
  let g := ticket (3994,4096) 12 true
  .leaf ⟨40,(11855685575192571670,12157665459056928801),[g x48,f x60,f x61,f x62,g x63,f x8,g x24,g x74,g x11],[]⟩
theorem leaf3994_4096 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 3994 4096 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w3994_4096 3994 4096 (by decide +kernel)

private def w5082_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5082,8192) 13 false
  let g := ticket (5082,8192) 13 true
  .leaf ⟨41,(67882794582395557721,109418989131512359209),[f x48,f x60,f x61,f x62,g x63,f x8,g x24,g x25,f x699,f x53,f x337,g x338,f x339],[]⟩
theorem leaf5082_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5082 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5082_8192 5082 8192 (by decide +kernel)

private def w5786_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (5786,8192) 13 false
  let g := ticket (5786,8192) 13 true
  .leaf ⟨41,(2862444035588329670,4052555153018976267),[g x48,f x60,f x61,f x62,g x63,f x8,g x308,f x307,g x306,f x147,f x192,f x752,f x751,g x129,g x128,f x37,g x839,g x838,g x1038,g x11],[]⟩
theorem leaf5786_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 5786 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w5786_8192 5786 8192 (by decide +kernel)

private def w7130_8192 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7130,8192) 13 false
  let g := ticket (7130,8192) 13 true
  .leaf ⟨41,(95237541865273647523,109418989131512359209),[f x48,f x60,f x61,f x62,g x63,g x215,f x1027,f x865,g x123,g x40],[]⟩
theorem leaf7130_8192 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7130 8192 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7130_8192 7130 8192 (by decide +kernel)

private def w7834_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (7834,16384) 14 false
  let g := ticket (7834,16384) 14 true
  .leaf ⟨42,(17440122707293831816,36472996377170786403),[g x48,f x60,f x61,f x62,g x63,g x215,f x96],[]⟩
theorem leaf7834_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 7834 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w7834_16384 7834 16384 (by decide +kernel)

private def w9178_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (9178,16384) 14 false
  let g := ticket (9178,16384) 14 true
  .leaf ⟨42,(61296144574075868663,109418989131512359209),[f x48,f x60,f x61,f x62,g x63,g x1026,g x136,f x105,g x1043,g x108],[]⟩
theorem leaf9178_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 9178 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w9178_16384 9178 16384 (by decide +kernel)

private def w16026_16384 : Row314RegisteredPathCover.Tree Slot :=
  let f := ticket (16026,16384) 14 false
  let g := ticket (16026,16384) 14 true
  .leaf ⟨42,(107029862687637675053,109418989131512359209),[g x48,f x60,f x61,f x62,g x63,f x8,g x308,f x307,g x306,f x147,f x192,f x752,f x751,g x129,g x128,f x37,f x96],[]⟩
theorem leaf16026_16384 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 16026 16384 :=
  Row314RegisteredPathCover.cover iv bk buyer (by decide +kernel) w16026_16384 16026 16384 (by decide +kernel)

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Required P buyer) 26 32 :=
  halves 26 32 (halves 26 64 (halves 26 128 (leaf26_256 iv bk) (halves 154 256 (halves 154 512 (halves 154 1024 (halves 154 2048 (leaf154_4096 iv bk) (leaf2202_4096 iv bk)) (leaf1178_2048 iv bk)) (halves 666 1024 (halves 666 2048 (leaf666_4096 iv bk) (leaf2714_4096 iv bk)) (halves 1690 2048 (halves 1690 4096 (leaf1690_8192 iv bk) (leaf5786_8192 iv bk)) (halves 3738 4096 (leaf3738_8192 iv bk) (halves 7834 8192 (leaf7834_16384 iv bk) (leaf16026_16384 iv bk)))))) (halves 410 512 (halves 410 1024 (halves 410 2048 (leaf410_4096 iv bk) (leaf2458_4096 iv bk)) (halves 1434 2048 (leaf1434_4096 iv bk) (leaf3482_4096 iv bk))) (halves 922 1024 (leaf922_2048 iv bk) (halves 1946 2048 (leaf1946_4096 iv bk) (leaf3994_4096 iv bk)))))) (halves 90 128 (halves 90 256 (leaf90_512 iv bk) (leaf346_512 iv bk)) (halves 218 256 (halves 218 512 (leaf218_1024 iv bk) (leaf730_1024 iv bk)) (halves 474 512 (leaf474_1024 iv bk) (halves 986 1024 (halves 986 2048 (halves 986 4096 (halves 986 8192 (leaf986_16384 iv bk) (leaf9178_16384 iv bk)) (leaf5082_8192 iv bk)) (halves 3034 4096 (leaf3034_8192 iv bk) (leaf7130_8192 iv bk))) (leaf2010_2048 iv bk)))))) (halves 58 64 (leaf58_128 iv bk) (leaf122_128 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed69BPaid016
