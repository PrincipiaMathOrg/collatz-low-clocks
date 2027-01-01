import Collatz.Community.Ledger.Row314Common13Exact32Shapes
import Collatz.Community.Ledger.Row314Common34C22
import Collatz.Community.Ledger.Row314Common34C30
import Collatz.Community.Ledger.Row314Common34C55
import Collatz.Community.Ledger.Row314Common34C92
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry024
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006

namespace CollatzConjecture.Row314Common13Exact32Shapes.Section345_729
open CollatzConjecture.Row314Common13Exact32Shapes Row314DirectAffineCoupons
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem wallet4 : Registered (372019762,1207959552) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j

private theorem wallet7 : Registered (2949771826,4831838208) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 j

private theorem wallet28 : Registered (3999368242,4831838208) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 j

private theorem wallet30 : Registered (975999538,1207959552) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 j

private theorem wallet69 : Registered (149900050,1358954496) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 j

private theorem wallet84 : Registered (257504875570,309237645312) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 j

private theorem wallet189 : Registered (17409682,21233664) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 j

private theorem wallet190 : Registered (24487570,21233664) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 j

private theorem wallet1066 : Registered (80683943986,309237645312) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet134 j

private theorem wallet2284 : Registered (123003630226,154618822656) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry2970 j

private theorem grant636 (i : ℕ) (ok : (2:ℕ).testBit i=true) : Span i 1074 2187 :=
  from_chart (hd:=116) (shape:=2) (bits:=2) (cross:=false) wallet1066 1187479054936767603265080 2417851639229258349412352 (by decide +kernel) i ok

private theorem grant637 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 345 2187 :=
  from_chart (hd:=84) (shape:=1) (bits:=3) (cross:=false) wallet190 11643326065887903445 73786976294838206464 (by decide +kernel) i ok

private theorem grant638 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 1803 2187 :=
  from_chart (hd:=84) (shape:=1) (bits:=3) (cross:=false) wallet189 60834643595780041088 73786976294838206464 (by decide +kernel) i ok

private theorem grant1884 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 1074 6561 :=
  from_chart (hd:=89) (shape:=1) (bits:=3) (cross:=false) wallet190 386549171528895704185 2361183241434822606848 (by decide +kernel) i ok

private theorem grant1885 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 3261 6561 :=
  from_chart (hd:=89) (shape:=1) (bits:=3) (cross:=false) wallet189 1173610252007169906468 2361183241434822606848 (by decide +kernel) i ok

private theorem grant1886 (i : ℕ) (ok : (1:ℕ).testBit i=true) : Span i 5448 59049 :=
  from_chart (hd:=90) (shape:=0) (bits:=1) (cross:=false) wallet28 212746455347812945 2305843009213693952 (by decide +kernel) i ok

private theorem grant1887 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 25131 59049 :=
  from_chart (hd:=101) (shape:=1) (bits:=3) (cross:=false) wallet84 31403545336076083087 73786976294838206464 (by decide +kernel) i ok

private theorem grant1888 (i : ℕ) (ok : (1:ℕ).testBit i=true) : Span i 44814 59049 :=
  from_chart (hd:=97) (shape:=0) (bits:=1) (cross:=false) wallet4 895987265616354430546 1180591620717411303424 (by decide +kernel) i ok

private theorem grant1889 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 12009 59049 :=
  from_chart (hd:=95) (shape:=1) (bits:=3) (cross:=false) wallet7 15006439492778703873 73786976294838206464 (by decide +kernel) i ok

private theorem grant1890 (i : ℕ) (ok : (1:ℕ).testBit i=true) : Span i 31692 59049 :=
  from_chart (hd:=104) (shape:=0) (bits:=1) (cross:=false) wallet2284 633633572123596363118 1180591620717411303424 (by decide +kernel) i ok

private theorem grant1891 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 51375 59049 :=
  from_chart (hd:=103) (shape:=1) (bits:=3) (cross:=false) wallet69 525908025529719533701324 604462909807314587353088 (by decide +kernel) i ok

private theorem grant1892 (i : ℕ) (ok : (1:ℕ).testBit i=true) : Span i 18570 19683 :=
  from_chart (hd:=103) (shape:=0) (bits:=1) (cross:=false) wallet30 71285736697120952772718 75557863725914323419136 (by decide +kernel) i ok

private theorem p0_5448_19683 : Span 0 5448 19683 := trits (grant1886 0 (by decide +kernel)) (grant1887 0 (by decide +kernel)) (grant1888 0 (by decide +kernel))
private theorem p0_12009_19683 : Span 0 12009 19683 := trits (grant1889 0 (by decide +kernel)) (grant1890 0 (by decide +kernel)) (grant1891 0 (by decide +kernel))
private theorem p0_5448_6561 : Span 0 5448 6561 := trits p0_5448_19683 p0_12009_19683 (grant1892 0 (by decide +kernel))
private theorem p0_1074_2187 : Span 0 1074 2187 := trits (grant1884 0 (by decide +kernel)) (grant1885 0 (by decide +kernel)) p0_5448_6561
private theorem p0_345_729 : Span 0 345 729 := trits (grant637 0 (by decide +kernel)) p0_1074_2187 (grant638 0 (by decide +kernel))
private theorem p1_345_729 : Span 1 345 729 := trits (grant637 1 (by decide +kernel)) (grant636 1 (by decide +kernel)) (grant638 1 (by decide +kernel))
theorem case0 : Span 0 345 729 := p0_345_729
theorem case1 : Span 1 345 729 := p1_345_729
end CollatzConjecture.Row314Common13Exact32Shapes.Section345_729

namespace CollatzConjecture.Row314Common13Exact32Shapes.Section426_729
open CollatzConjecture.Row314Common13Exact32Shapes Row314DirectAffineCoupons
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem wallet4 : Registered (372019762,1207959552) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j

private theorem grant326 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 426 729 :=
  from_chart (hd:=106) (shape:=1) (bits:=3) (cross:=false) wallet4 353308926929407180353263 604462909807314587353088 (by decide +kernel) i ok


theorem case0 : Span 0 426 729 := (grant326 0 (by decide +kernel))
theorem case1 : Span 1 426 729 := (grant326 1 (by decide +kernel))
end CollatzConjecture.Row314Common13Exact32Shapes.Section426_729

namespace CollatzConjecture.Row314Common13Exact32Shapes.Section669_729
open CollatzConjecture.Row314Common13Exact32Shapes Row314DirectAffineCoupons
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem wallet5 : Registered (37674436402,38654705664) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 j

private theorem grant325 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 669 729 :=
  from_chart (hd:=111) (shape:=1) (bits:=3) (cross:=false) wallet5 554796563531845376137625 604462909807314587353088 (by decide +kernel) i ok


theorem case0 : Span 0 669 729 := (grant325 0 (by decide +kernel))
theorem case1 : Span 1 669 729 := (grant325 1 (by decide +kernel))
end CollatzConjecture.Row314Common13Exact32Shapes.Section669_729

namespace CollatzConjecture.Row314Common13Exact32Shapes.Section2046_2187
open CollatzConjecture.Row314Common13Exact32Shapes Row314DirectAffineCoupons
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem wallet0 : Registered (290319321394,309237645312) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 j

private theorem wallet1 : Registered (100590856498,309237645312) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 j

private theorem wallet4 : Registered (372019762,1207959552) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j

private theorem wallet9 : Registered (1111505176882,1236950581248) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 j

private theorem wallet21 : Registered (269733682,301989888) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 j

private theorem wallet32 : Registered (11078111026,14495514624) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 j

private theorem wallet34 : Registered (1414434610,14495514624) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 j

private theorem wallet42 : Registered (76687321906,77309411328) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 j

private theorem wallet54 : Registered (1493970994,4831838208) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 j

private theorem wallet87 : Registered (2320404274,28991029248) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet143 j

private theorem wallet93 : Registered (2026081935154,3710851743744) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet52 j

private theorem wallet175 : Registered (172013266,301989888) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry119 j

private theorem wallet189 : Registered (17409682,21233664) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 j

private theorem wallet205 : Registered (33945011506,154618822656) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet86 j

private theorem wallet218 : Registered (3029483314,38654705664) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet164 j

private theorem wallet309 : Registered (32399111890,173946175488) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry719 j

private theorem wallet311 : Registered (21647757106,28991029248) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet167 j

private theorem wallet672 : Registered (15731157394,14495514624) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry499 j

private theorem wallet2269 : Registered (461729170,859963392) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry977 j

private theorem wallet3375 : Registered (97889505490,154618822656) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1780 j

private theorem grant548 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 17355 19683 :=
  from_chart (hd:=101) (shape:=1) (bits:=3) (cross:=false) wallet1 65060225620144019549 73786976294838206464 (by decide +kernel) i ok

private theorem grant549 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 10794 19683 :=
  from_chart (hd:=99) (shape:=1) (bits:=3) (cross:=false) wallet42 40464566855197950727 73786976294838206464 (by decide +kernel) i ok

private theorem grant550 (i : ℕ) (ok : (2:ℕ).testBit i=true) : Span i 23916 59049 :=
  from_chart (hd:=105) (shape:=2) (bits:=2) (cross:=true) wallet93 119541179180120117827 295147905179352825856 (by decide +kernel) i ok

private theorem grant551 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 1952850 4782969 :=
  from_chart (hd:=109) (shape:=1) (bits:=3) (cross:=false) wallet218 61699409635801941938822 151115727451828646838272 (by decide +kernel) i ok

private theorem grant552 (i : ℕ) (ok : (2:ℕ).testBit i=true) : Span i 358527 4782969 :=
  from_chart (hd:=113) (shape:=2) (bits:=2) (cross:=false) wallet54 1449920062104626303069635 19342813113834066795298816 (by decide +kernel) i ok

private theorem grant553 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 3547173 4782969 :=
  from_chart (hd:=106) (shape:=1) (bits:=3) (cross:=true) wallet309 28017829696602872721228 37778931862957161709568 (by decide +kernel) i ok

private theorem grant554 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 1421409 1594323 :=
  from_chart (hd:=102) (shape:=1) (bits:=3) (cross:=false) wallet175 134726319756796276870375 151115727451828646838272 (by decide +kernel) i ok

private theorem grant555 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 889968 1594323 :=
  from_chart (hd:=114) (shape:=1) (bits:=3) (cross:=false) wallet4 86378916460735209394467740 154742504910672534362390528 (by decide +kernel) i ok

private theorem grant556 (i : ℕ) (ok : (2:ℕ).testBit i=true) : Span i 181380 531441 :=
  from_chart (hd:=108) (shape:=2) (bits:=2) (cross:=true) wallet3375 6446949402015248498561 18889465931478580854784 (by decide +kernel) i ok

private theorem grant557 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 1067115 1594323 :=
  from_chart (hd:=104) (shape:=1) (bits:=3) (cross:=false) wallet34 25286261747430811059912 37778931862957161709568 (by decide +kernel) i ok

private theorem grant558 (i : ℕ) (ok : (2:ℕ).testBit i=true) : Span i 535674 1594323 :=
  from_chart (hd:=92) (shape:=2) (bits:=2) (cross:=false) wallet2269 12693284459778423823389 37778931862957161709568 (by decide +kernel) i ok

private theorem grant559 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 4233 1594323 :=
  from_chart (hd:=104) (shape:=1) (bits:=3) (cross:=false) wallet32 100307172126036586866 37778931862957161709568 (by decide +kernel) i ok

private theorem grant560 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 122331 177147 :=
  from_chart (hd:=107) (shape:=1) (bits:=3) (cross:=false) wallet9 815272472638721992338 1180591620717411303424 (by decide +kernel) i ok

private theorem grant561 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 63282 531441 :=
  from_chart (hd:=109) (shape:=1) (bits:=3) (cross:=true) wallet87 71977289796195821431060 604462909807314587353088 (by decide +kernel) i ok

private theorem grant562 (i : ℕ) (ok : (2:ℕ).testBit i=true) : Span i 417576 531441 :=
  from_chart (hd:=108) (shape:=2) (bits:=2) (cross:=false) wallet672 474952563001072212999788 604462909807314587353088 (by decide +kernel) i ok

private theorem grant563 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 240429 531441 :=
  from_chart (hd:=109) (shape:=1) (bits:=3) (cross:=true) wallet311 273464926398634017215422 604462909807314587353088 (by decide +kernel) i ok

private theorem grant564 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 43599 59049 :=
  from_chart (hd:=100) (shape:=1) (bits:=3) (cross:=false) wallet205 54480953559976098278 73786976294838206464 (by decide +kernel) i ok

private theorem grant565 (i : ℕ) (ok : (2:ℕ).testBit i=true) : Span i 2046 6561 :=
  from_chart (hd:=116) (shape:=2) (bits:=2) (cross:=false) wallet0 754026594494368215816115 2417851639229258349412352 (by decide +kernel) i ok

private theorem grant566 (i : ℕ) (ok : (3:ℕ).testBit i=true) : Span i 6420 6561 :=
  from_chart (hd:=100) (shape:=1) (bits:=3) (cross:=false) wallet21 36967620114279277845150 37778931862957161709568 (by decide +kernel) i ok

private theorem grant1895 (i : ℕ) (ok : (1:ℕ).testBit i=true) : Span i 2046 2187 :=
  from_chart (hd:=74) (shape:=0) (bits:=1) (cross:=false) wallet189 67415230974051494 72057594037927936 (by decide +kernel) i ok

private theorem p1_4233_531441 : Span 1 4233 531441 := trits (grant559 1 (by decide +kernel)) (grant558 1 (by decide +kernel)) (grant557 1 (by decide +kernel))
private theorem p1_358527_1594323 : Span 1 358527 1594323 := trits (grant552 1 (by decide +kernel)) (grant551 1 (by decide +kernel)) (grant553 1 (by decide +kernel))
private theorem p1_358527_531441 : Span 1 358527 531441 := trits p1_358527_1594323 (grant555 1 (by decide +kernel)) (grant554 1 (by decide +kernel))
private theorem p1_4233_177147 : Span 1 4233 177147 := trits p1_4233_531441 (grant556 1 (by decide +kernel)) p1_358527_531441
private theorem p1_63282_177147 : Span 1 63282 177147 := trits (grant561 1 (by decide +kernel)) (grant563 1 (by decide +kernel)) (grant562 1 (by decide +kernel))
private theorem p1_4233_59049 : Span 1 4233 59049 := trits p1_4233_177147 p1_63282_177147 (grant560 1 (by decide +kernel))
private theorem p1_4233_19683 : Span 1 4233 19683 := trits p1_4233_59049 (grant550 1 (by decide +kernel)) (grant564 1 (by decide +kernel))
private theorem p1_4233_6561 : Span 1 4233 6561 := trits p1_4233_19683 (grant549 1 (by decide +kernel)) (grant548 1 (by decide +kernel))
private theorem p1_2046_2187 : Span 1 2046 2187 := trits (grant565 1 (by decide +kernel)) p1_4233_6561 (grant566 1 (by decide +kernel))
theorem case0 : Span 0 2046 2187 := (grant1895 0 (by decide +kernel))
theorem case1 : Span 1 2046 2187 := p1_2046_2187
end CollatzConjecture.Row314Common13Exact32Shapes.Section2046_2187
