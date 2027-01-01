import Collatz.Community.Ledger.Row314B02OddPaths
import Collatz.Community.Ledger.Row314Common34F15
import Collatz.Community.Ledger.Row314Common34F17
import Collatz.Community.Ledger.Row314Common34F38
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor022

namespace CollatzConjecture.Row314B02H11Incidence12
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def buyer : Line := (55631321960468626,328683126924509184)

private def branch0 : Line := (55631321960468626,657366253849018368)

private theorem p0_0 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (342957976866173675,4052555153018976267) :=
  ordinary inv branch0 branch0 (342957976866173675,4052555153018976267) 37 (by decide +kernel)

private theorem p0_1 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (12702147291339767,150094635296999121) :=
  ordinary inv branch0 (upper branch0) (12702147291339767,150094635296999121) 37 (by decide +kernel)

private theorem p0_2 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (342957976866173675,4052555153018976267) :=
  chain (p0_1 inv) (purchased inv branch0 (578518066,1207959552) (39071655478408696,461689330549653504) (12702147291339767,150094635296999121) (342957976866173675,4052555153018976267) 73 CollatzConjecture.Row314Shared54Coupons.wallet44 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem c0_0_1 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 0 1 :=
  closeLeaf inv (p0_0 inv) (p0_2 inv) 0 1 0 (342957976866173675,4052555153018976267)
    (by decide +kernel) (by decide +kernel)

private theorem settle0 (u : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (room : Room P branch0 u) : Q P (value branch0 u) := by
  have test := c0_0_1 inv u
  simp only [Nat.one_mul,Nat.zero_add] at test
  have eq := test room
  rw [upper_value branch0 (by decide +kernel)] at eq
  exact eq

private def branch1 : Line := (384314448884977810,657366253849018368)

private theorem p1_0 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (789745184458553936,1350851717672992089) :=
  ordinary inv branch1 branch1 (789745184458553936,1350851717672992089) 37 (by decide +kernel)

private theorem p1_1 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (29249821646613109,50031545098999707) :=
  ordinary inv branch1 (upper branch1) (29249821646613109,50031545098999707) 37 (by decide +kernel)

private theorem p1_2 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (7107706660126985416,12157665459056928801) :=
  chain (p1_0 inv) (flip (purchased inv branch1 (895361842,1207959552) (1249612596079793,2137450604396544) (7107706660126985416,12157665459056928801) (789745184458553936,1350851717672992089) 70 CollatzConjecture.Row314Shared54Coupons.wallet254 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p1_3 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (789745184458553935,1350851717672992089) :=
  chain (p1_1 inv) (purchased inv branch1 (43461082162,77309411328) (10982923207732,18786186952704) (29249821646613109,50031545098999707) (789745184458553935,1350851717672992089) 66 CollatzConjecture.Row314Shared54Coupons.wallet62 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_4 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (21323119980380956238,36472996377170786403) :=
  chain (p1_3 inv) (purchased inv branch1 (372019762,1207959552) (3332300256212783,5699868278390784) (789745184458553935,1350851717672992089) (21323119980380956238,36472996377170786403) 73 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_5 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (789745184458553936,1350851717672992089) :=
  chain (p1_2 inv) (flip (purchased inv branch1 (45612760114,77309411328) (370255584023642,633318697598976) (789745184458553936,1350851717672992089) (7107706660126985416,12157665459056928801) 79 CollatzConjecture.Row314Common34Coupons.wallet502 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p1_6 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (63969359941142868502,109418989131512359209) :=
  chain (p1_5 inv) (purchased inv branch1 (1460530,603979776) (607311721694779756,1038800993736720384) (789745184458553936,1350851717672992089) (63969359941142868502,109418989131512359209) 70 CollatzConjecture.Row314Shared54Coupons.wallet5 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_7 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (63969359941142868539,109418989131512359209) :=
  chain (p1_5 inv) (purchased inv branch1 (16391605042,38654705664) (7497675576478762,12824703626379264) (789745184458553936,1350851717672992089) (63969359941142868539,109418989131512359209) 76 CollatzConjecture.Row314Shared54Coupons.wallet23 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_8 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (21323119980380956177,36472996377170786403) :=
  chain (p1_5 inv) (flip (purchased inv branch1 (7888315186,38654705664) (1316464298750729,2251799813685248) (21323119980380956177,36472996377170786403) (789745184458553936,1350851717672992089) 83 CollatzConjecture.Row314Common34Coupons.wallet1235 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p1_9 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (21323119980380956417,36472996377170786403) :=
  chain (p1_1 inv) (flip (purchased inv branch1 (294156082,603979776) (5924089344378281,10133099161583616) (21323119980380956417,36472996377170786403) (29249821646613109,50031545098999707) 76 CollatzConjecture.Row314Shared54Coupons.wallet216 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p1_10 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (7107706660126985387,12157665459056928801) :=
  chain (p1_1 inv) (purchased inv branch1 (2949771826,4831838208) (3949392896252187,6755399441055744) (29249821646613109,50031545098999707) (7107706660126985387,12157665459056928801) 80 CollatzConjecture.Row314Shared54Coupons.wallet54 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_11 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (21323119980380956274,36472996377170786403) :=
  chain (p1_1 inv) (purchased inv branch1 (35092661554,38654705664) (987348224063046,1688849860263936) (29249821646613109,50031545098999707) (21323119980380956274,36472996377170786403) 81 CollatzConjecture.Row314Common34Coupons.wallet174 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_12 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (263248394819517980,450283905890997363) :=
  chain (p1_1 inv) (purchased inv branch1 (269733682,301989888) (11848178688756562,20266198323167232) (29249821646613109,50031545098999707) (263248394819517980,450283905890997363) 76 CollatzConjecture.Row314Shared54Coupons.wallet24 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_13 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (2369235553375661803,4052555153018976267) :=
  chain (p1_3 inv) (purchased inv branch1 (363824434,603979776) (35544536066269688,60798594969501696) (789745184458553935,1350851717672992089) (2369235553375661803,4052555153018976267) 77 CollatzConjecture.Row314Shared54Coupons.wallet36 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_14 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (21323119980380956181,36472996377170786403) :=
  chain (p1_5 inv) (purchased inv branch1 (18347083570,38654705664) (2499225192159587,4274901208793088) (789745184458553936,1350851717672992089) (21323119980380956181,36472996377170786403) 76 CollatzConjecture.Row314Shared54Coupons.wallet38 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_15 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (7107706660126985396,12157665459056928801) :=
  chain (p1_14 inv) (flip (purchased inv branch1 (23220527410,48922361856) (2499225192159587,4274901208793088) (7107706660126985396,12157665459056928801) (21323119980380956181,36472996377170786403) 70 CollatzConjecture.Row314Shared54Coupons.wallet133 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p1_16 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (7107706660126985434,12157665459056928801) :=
  chain (p1_12 inv) (purchased inv branch1 (372019762,1207959552) (1334425169739506,2282521714753536) (263248394819517980,450283905890997363) (7107706660126985434,12157665459056928801) 59 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_17 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (87749464939839326,150094635296999121) :=
  chain (p1_8 inv) (purchased inv branch1 (268571787058,309237645312) (624806298039896,1068725302198272) (21323119980380956177,36472996377170786403) (87749464939839326,150094635296999121) 77 CollatzConjecture.Row314Shared54Coupons.wallet117 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_18 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (63969359941142869040,109418989131512359209) :=
  chain (p1_1 inv) (purchased inv branch1 (454445362,603979776) (539832641506470898,923378661099307008) (29249821646613109,50031545098999707) (63969359941142869040,109418989131512359209) 73 CollatzConjecture.Row314Shared54Coupons.wallet0 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_19 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (1727172718410857464039,2954312706550833698643) :=
  chain (p1_18 inv) (purchased inv branch1 (975999538,1207959552) (170806421726656807,292162779488452608) (63969359941142869040,109418989131512359209) (1727172718410857464039,2954312706550833698643) 66 CollatzConjecture.Row314Shared54Coupons.wallet35 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_20 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (29249821646613110,50031545098999707) :=
  chain (p1_19 inv) (purchased inv branch1 (37025155378,77309411328) (104134383006649,178120883699712) (1727172718410857464039,2954312706550833698643) (29249821646613110,50031545098999707) 74 CollatzConjecture.Row314Shared54Coupons.wallet542 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_21 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (7107706660126985324,12157665459056928801) :=
  chain (p1_1 inv) (flip (purchased inv branch1 (290319321394,309237645312) (277691688017731,474989023199232) (7107706660126985324,12157665459056928801) (29249821646613109,50031545098999707) 79 CollatzConjecture.Row314Shared54Coupons.wallet27 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p1_22 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (1727172718410857433068,2954312706550833698643) :=
  chain (p1_21 inv) (flip (purchased inv branch1 (22964711986,24461180928) (277691688017731,474989023199232) (1727172718410857433068,2954312706550833698643) (7107706660126985324,12157665459056928801) 69 CollatzConjecture.Row314Shared54Coupons.wallet217 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p1_23 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (191908079823428603675,328256967394537077627) :=
  chain (p1_22 inv) (flip (purchased inv branch1 (326609238322,347892350976) (277691688017731,474989023199232) (191908079823428603675,328256967394537077627) (1727172718410857433068,2954312706550833698643) 76 CollatzConjecture.Row314Common34Coupons.wallet544 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p1_24 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (2369235553375661774,4052555153018976267) :=
  chain (p1_23 inv) (flip (purchased inv branch1 (1306436953906,1391569403904) (277691688017731,474989023199232) (2369235553375661774,4052555153018976267) (191908079823428603675,328256967394537077627) 78 CollatzConjecture.Row314Shared54Coupons.wallet97 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p1_25 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (191908079823428607374,328256967394537077627) :=
  chain (p1_12 inv) (flip (purchased inv branch1 (161613874,301989888) (479851236894640799,820781032088272896) (191908079823428607374,328256967394537077627) (263248394819517980,450283905890997363) 75 CollatzConjecture.Row314Shared54Coupons.wallet28 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p1_26 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (21323119980380956180,36472996377170786403) :=
  chain (p1_7 inv) (flip (purchased inv branch1 (70029874,1207959552) (71089072132539377,121597189939003392) (21323119980380956180,36472996377170786403) (63969359941142868539,109418989131512359209) 79 CollatzConjecture.Row314Shared54Coupons.wallet49 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p1_27 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (263248394819517977,450283905890997363) :=
  chain (p1_17 inv) (flip (purchased inv branch1 (372019762,1207959552) (213267216397618130,364791569817010176) (263248394819517977,450283905890997363) (87749464939839326,150094635296999121) 79 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem c1_0_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 0 4 :=
  closeLeaf inv (p1_17 inv) (p1_12 inv) 0 4 2 (65812098704879495,450283905890997363)
    (by decide +kernel) (by decide +kernel)

private theorem c1_2_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 2 64 :=
  closeLeaf inv (p1_6 inv) (p1_10 inv) 2 64 6 (13256593978320355637,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c1_34_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 34 64 :=
  closeLeaf inv (p1_17 inv) (p1_20 inv) 34 64 6 (243326581173647318,450283905890997363)
    (by decide +kernel) (by decide +kernel)

private theorem c1_18_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 18 128 :=
  closeLeaf inv (p1_2 inv) (p1_13 inv) 18 128 7 (15886805971159104176,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c1_82_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 82 512 :=
  closeLeaf inv (p1_0 inv) (p1_3 inv) 82 512 9 (52947225402686462837,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c1_338_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 338 2048 :=
  closeLeaf inv (p1_7 inv) (p1_10 inv) 338 2048 11 (488420345474898753707,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c1_1362_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 1362 2048 :=
  closeLeaf inv (p1_15 inv) (p1_4 inv) 1362 2048 11 (655192232916771867677,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c1_850_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 850 2048 :=
  closeLeaf inv (p1_8 inv) (p1_10 inv) 850 2048 11 (3680995566337821535103,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c1_1874_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 1874 2048 :=
  closeLeaf inv (p1_2 inv) (p1_11 inv) 1874 2048 11 (901384958462674675898,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c1_210_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 210 256 :=
  closeLeaf inv (p1_6 inv) (p1_10 inv) 210 256 8 (2430206410523773180331,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c1_50_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 50 128 :=
  closeLeaf inv (p1_0 inv) (p1_3 inv) 50 128 7 (14413851084679064660,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c1_114_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 114 512 :=
  closeLeaf inv (p1_17 inv) (p1_20 inv) 114 512 9 (2720862439438704824,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c1_370_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 370 512 :=
  closeLeaf inv (p1_0 inv) (p1_25 inv) 370 512 9 (712775308686340707008,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c1_242_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 242 4096 :=
  closeLeaf inv (p1_2 inv) (p1_13 inv) 242 4096 12 (1574716218098977908389,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c1_2290_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 2290 4096 :=
  closeLeaf inv (p1_26 inv) (p1_24 inv) 2290 4096 12 (550708273984360353788,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c1_1266_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 1266 2048 :=
  closeLeaf inv (p1_0 inv) (p1_9 inv) 1266 2048 11 (609031096876915091138,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c1_754_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 754 1024 :=
  closeLeaf inv (p1_17 inv) (p1_20 inv) 754 1024 10 (26876916394889798738,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c1_498_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 498 1024 :=
  closeLeaf inv (p1_26 inv) (p1_24 inv) 498 1024 10 (53276001901791306401,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c1_1010_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 1010 1024 :=
  closeLeaf inv (p1_2 inv) (p1_13 inv) 1010 1024 10 (2915608404623782122155,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c1_10_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 10 16 :=
  closeLeaf inv (p1_17 inv) (p1_1 inv) 10 16 4 (297880465858093226,450283905890997363)
    (by decide +kernel) (by decide +kernel)

private theorem c1_6_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 6 8 :=
  closeLeaf inv (p1_0 inv) (p1_16 inv) 6 8 3 (10006712426808569780,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c1_1_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 1 8 :=
  closeLeaf inv (p1_27 inv) (p1_3 inv) 1 8 3 (267574612766443253,1350851717672992089)
    (by decide +kernel) (by decide +kernel)

private theorem c1_5_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 5 8 :=
  closeLeaf inv (p1_0 inv) (p1_3 inv) 5 8 3 (2829001414808817893,4052555153018976267)
    (by decide +kernel) (by decide +kernel)

private theorem c1_3_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 3 8 :=
  closeLeaf inv (p1_17 inv) (p1_12 inv) 3 8 3 (605287542184691276,1350851717672992089)
    (by decide +kernel) (by decide +kernel)

private theorem c1_7_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 7 8 :=
  closeLeaf inv (p1_27 inv) (p1_13 inv) 7 8 3 (3842140203063561959,4052555153018976267)
    (by decide +kernel) (by decide +kernel)

private theorem c1_2_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 2 32 :=
  halves 2 32 (c1_2_64 inv) (c1_34_64 inv)

private theorem c1_338_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 338 1024 :=
  halves 338 1024 (c1_338_2048 inv) (c1_1362_2048 inv)

private theorem c1_850_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 850 1024 :=
  halves 850 1024 (c1_850_2048 inv) (c1_1874_2048 inv)

private theorem c1_338_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 338 512 :=
  halves 338 512 (c1_338_1024 inv) (c1_850_1024 inv)

private theorem c1_82_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 82 256 :=
  halves 82 256 (c1_82_512 inv) (c1_338_512 inv)

private theorem c1_82_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 82 128 :=
  halves 82 128 (c1_82_256 inv) (c1_210_256 inv)

private theorem c1_18_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 18 64 :=
  halves 18 64 (c1_18_128 inv) (c1_82_128 inv)

private theorem c1_114_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 114 256 :=
  halves 114 256 (c1_114_512 inv) (c1_370_512 inv)

private theorem c1_242_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 242 2048 :=
  halves 242 2048 (c1_242_4096 inv) (c1_2290_4096 inv)

private theorem c1_242_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 242 1024 :=
  halves 242 1024 (c1_242_2048 inv) (c1_1266_2048 inv)

private theorem c1_242_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 242 512 :=
  halves 242 512 (c1_242_1024 inv) (c1_754_1024 inv)

private theorem c1_498_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 498 512 :=
  halves 498 512 (c1_498_1024 inv) (c1_1010_1024 inv)

private theorem c1_242_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 242 256 :=
  halves 242 256 (c1_242_512 inv) (c1_498_512 inv)

private theorem c1_114_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 114 128 :=
  halves 114 128 (c1_114_256 inv) (c1_242_256 inv)

private theorem c1_50_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 50 64 :=
  halves 50 64 (c1_50_128 inv) (c1_114_128 inv)

private theorem c1_18_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 18 32 :=
  halves 18 32 (c1_18_64 inv) (c1_50_64 inv)

private theorem c1_2_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 2 16 :=
  halves 2 16 (c1_2_32 inv) (c1_18_32 inv)

private theorem c1_2_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 2 8 :=
  halves 2 8 (c1_2_16 inv) (c1_10_16 inv)

private theorem c1_2_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 2 4 :=
  halves 2 4 (c1_2_8 inv) (c1_6_8 inv)

private theorem c1_0_2 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 0 2 :=
  halves 0 2 (c1_0_4 inv) (c1_2_4 inv)

private theorem c1_1_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 1 4 :=
  halves 1 4 (c1_1_8 inv) (c1_5_8 inv)

private theorem c1_3_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 3 4 :=
  halves 3 4 (c1_3_8 inv) (c1_7_8 inv)

private theorem c1_1_2 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 1 2 :=
  halves 1 2 (c1_1_4 inv) (c1_3_4 inv)

private theorem c1_0_1 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 0 1 :=
  halves 0 1 (c1_0_2 inv) (c1_1_2 inv)

private theorem settle1 (u : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (room : Room P branch1 u) : Q P (value branch1 u) := by
  have test := c1_0_1 inv u
  simp only [Nat.one_mul,Nat.zero_add] at test
  have eq := test room
  rw [upper_value branch1 (by decide +kernel)] at eq
  exact eq

theorem at_price (j : ℕ) {P : ℕ → Prop} (inv : Inv P) (room : Room P buyer j) :
    Q P (value buyer j) := by
  obtain ⟨u,h | h⟩ : ∃ u : ℕ, j=2*u ∨ j=1+2*u := ⟨j/2,by omega⟩
  · have addr : value buyer j = value branch0 u := by unfold value buyer branch0; omega
    rcases room with ⟨price,below⟩
    rw [addr] at price below ⊢
    exact settle0 u inv ⟨price,below⟩
  · have addr : value buyer j = value branch1 u := by unfold value buyer branch1; omega
    rcases room with ⟨price,below⟩
    rw [addr] at price below ⊢
    exact settle1 u inv ⟨price,below⟩

#print axioms at_price
end CollatzConjecture.Row314B02H11Incidence12
