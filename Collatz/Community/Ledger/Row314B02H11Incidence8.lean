import Collatz.Community.Ledger.Row314B02OddPaths
import Collatz.Community.Ledger.Row314Common34F14
import Collatz.Community.Ledger.Row314Exact30ComplementWallet051
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor022
import Collatz.Community.Ledger.Row314Shared54Floor026

namespace CollatzConjecture.Row314B02H11Incidence8
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def buyer : Line := (246214267702268050,277326388342554624)

private def branch0 : Line := (246214267702268050,554652776685109248)

private theorem p0_0 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (66628064023323541,150094635296999121) :=
  ordinary inv branch0 branch0 (66628064023323541,150094635296999121) 32 (by decide +kernel)

private theorem p0_1 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (199884192069970624,450283905890997363) :=
  ordinary inv branch0 (upper branch0) (199884192069970624,450283905890997363) 32 (by decide +kernel)

private theorem p0_2 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (5396873185889206814,12157665459056928801) :=
  chain (p0_0 inv) (purchased inv branch0 (33142546738,38654705664) (3202299066797775,7213895789838336) (66628064023323541,150094635296999121) (5396873185889206814,12157665459056928801) 72 CollatzConjecture.Row314Shared54Coupons.wallet18 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_3 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (16190619557667620483,36472996377170786403) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (109715558194,231928233984) (562269246296454,1266637395197952) (16190619557667620483,36472996377170786403) (199884192069970624,450283905890997363) 80 CollatzConjecture.Row314Shared54Coupons.wallet640 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_4 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (199884192069970622,450283905890997363) :=
  chain (p0_0 inv) (purchased inv branch0 (372019762,1207959552) (374846164197636,844424930131968) (66628064023323541,150094635296999121) (199884192069970622,450283905890997363) 75 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_5 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (1798957728629735573,4052555153018976267) :=
  chain (p0_1 inv) (purchased inv branch0 (372019762,1207959552) (10120846433336180,22799473113563136) (199884192069970624,450283905890997363) (1798957728629735573,4052555153018976267) 75 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_6 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (5396873185889206739,12157665459056928801) :=
  chain (p0_4 inv) (flip (purchased inv branch0 (11934093106,38654705664) (374846164197636,844424930131968) (5396873185889206739,12157665459056928801) (199884192069970622,450283905890997363) 80 CollatzConjecture.Row314Shared54Coupons.wallet158 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_7 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (1798957728629735579,4052555153018976267) :=
  chain (p0_5 inv) (flip (purchased inv branch0 (107067702322,154618822656) (843403869444681,1899956092796928) (1798957728629735579,4052555153018976267) (1798957728629735573,4052555153018976267) 80 CollatzConjecture.Row314Shared54Coupons.wallet536 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_8 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (5396873185889206730,12157665459056928801) :=
  chain (p0_4 inv) (purchased inv branch0 (34935284530,38654705664) (1601149533398887,3606947894919168) (199884192069970622,450283905890997363) (5396873185889206730,12157665459056928801) 71 CollatzConjecture.Row314Shared54Coupons.wallet237 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_9 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (16190619557667620182,36472996377170786403) :=
  chain (p0_8 inv) (flip (purchased inv branch0 (1627863346,2415919104) (5403879675221246,12173449145352192) (16190619557667620182,36472996377170786403) (5396873185889206730,12157665459056928801) 64 CollatzConjecture.Row314Shared54Coupons.wallet12 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_10 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (16190619557667620215,36472996377170786403) :=
  chain (p0_6 inv) (flip (purchased inv branch0 (412706098,603979776) (136631426850038434,307792887033102336) (16190619557667620215,36472996377170786403) (5396873185889206739,12157665459056928801) 73 CollatzConjecture.Row314Shared54Coupons.wallet73 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_11 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (5396873185889206742,12157665459056928801) :=
  chain (p0_4 inv) (purchased inv branch0 (269733682,301989888) (4559523475967926,10271347716390912) (199884192069970622,450283905890997363) (5396873185889206742,12157665459056928801) 56 CollatzConjecture.Row314Shared54Coupons.wallet24 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_12 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (5396873185889206744,12157665459056928801) :=
  chain (p0_11 inv) (flip (purchased inv branch0 (16391605042,38654705664) (210850967361170,474989023199232) (5396873185889206744,12157665459056928801) (5396873185889206742,12157665459056928801) 76 CollatzConjecture.Row314Shared54Coupons.wallet23 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_13 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (1798957728629735581,4052555153018976267) :=
  chain (p0_12 inv) (purchased inv branch0 (363824434,603979776) (45543808950012811,102597629011034112) (5396873185889206744,12157665459056928801) (1798957728629735581,4052555153018976267) 73 CollatzConjecture.Row314Shared54Coupons.wallet36 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_14 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (48571858673002861364,109418989131512359209) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (161613874,301989888) (194539668307964883,438244169232678912) (48571858673002861364,109418989131512359209) (199884192069970624,450283905890997363) 63 CollatzConjecture.Row314Shared54Coupons.wallet28 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_15 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3934320552513231770459,8862938119652501095929) :=
  chain (p0_14 inv) (purchased inv branch0 (578518066,1207959552) (2279761737983963,5135673858195456) (48571858673002861364,109418989131512359209) (3934320552513231770459,8862938119652501095929) 57 CollatzConjecture.Row314Shared54Coupons.wallet44 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_16 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (16190619557667620456,36472996377170786403) :=
  chain (p0_15 inv) (purchased inv branch0 (37025155378,77309411328) (2279761737983963,5135673858195456) (3934320552513231770459,8862938119652501095929) (16190619557667620456,36472996377170786403) 63 CollatzConjecture.Row314Shared54Coupons.wallet542 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_17 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (35408884972619085724561,79766443076872509863361) :=
  chain (p0_0 inv) (purchased inv branch0 (38665594162,38654705664) (5997538627162180,13510798882111488) (66628064023323541,150094635296999121) (35408884972619085724561,79766443076872509863361) 84 CollatzConjecture.Row314Shared54Coupons.wallet227 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_18 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (1798957728629735600,4052555153018976267) :=
  chain (p0_17 inv) (flip (purchased inv branch0 (36702106930,36691771392) (5997538627162180,13510798882111488) (1798957728629735600,4052555153018976267) (35408884972619085724561,79766443076872509863361) 76 CollatzConjecture.Row314Exact30ComplementWallets.ray1243 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_19 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (5396873185889206741,12157665459056928801) :=
  chain (p0_11 inv) (purchased inv branch0 (23220527410,48922361856) (2998769313581090,6755399441055744) (5396873185889206742,12157665459056928801) (5396873185889206741,12157665459056928801) 77 CollatzConjecture.Row314Shared54Coupons.wallet133 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_20 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (1311440184171077246021,2954312706550833698643) :=
  chain (p0_4 inv) (purchased inv branch0 (3999368242,4831838208) (1897658706250533,4274901208793088) (199884192069970622,450283905890997363) (1311440184171077246021,2954312706550833698643) 73 CollatzConjecture.Row314Shared54Coupons.wallet10 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_21 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (16190619557667620323,36472996377170786403) :=
  chain (p0_20 inv) (flip (purchased inv branch0 (47992418866,57982058496) (1897658706250533,4274901208793088) (16190619557667620323,36472996377170786403) (1311440184171077246021,2954312706550833698643) 75 CollatzConjecture.Row314Shared54Coupons.wallet513 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_22 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (16190619557667620402,36472996377170786403) :=
  chain (p0_18 inv) (purchased inv branch0 (808458706738,3710851743744) (18763471094518,42268920643584) (1798957728629735600,4052555153018976267) (16190619557667620402,36472996377170786403) 68 CollatzConjecture.Row314Common34Coupons.wallet449 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_23 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (1798957728629735606,4052555153018976267) :=
  chain (p0_22 inv) (flip (purchased inv branch0 (1627863346,2415919104) (3795317412501067,8549802417586176) (1798957728629735606,4052555153018976267) (16190619557667620402,36472996377170786403) 73 CollatzConjecture.Row314Shared54Coupons.wallet12 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem c0_0_2 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 0 2 :=
  closeLeaf inv (p0_0 inv) (p0_1 inv) 0 2 1 (99942096034985312,450283905890997363)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1 4 :=
  closeLeaf inv (p0_6 inv) (p0_7 inv) 1 4 2 (4388634661236533885,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3 8 :=
  closeLeaf inv (p0_19 inv) (p0_7 inv) 3 8 3 (5233733695382499143,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_7_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7 16 :=
  closeLeaf inv (p0_13 inv) (p0_7 inv) 7 16 4 (5656283212455481772,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_15_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 15 128 :=
  closeLeaf inv (p0_4 inv) (p0_3 inv) 15 128 7 (13202005434731939450,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_79_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 79 1024 :=
  closeLeaf inv (p0_2 inv) (p0_16 inv) 79 1024 10 (229201312501647401807,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_591_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 591 1024 :=
  closeLeaf inv (p0_23 inv) (p0_16 inv) 591 1024 10 (5119072997331192753386,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_335_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 335 1024 :=
  closeLeaf inv (p0_9 inv) (p0_5 inv) 335 1024 10 (322593163046451942149,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_847_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 847 2048 :=
  closeLeaf inv (p0_2 inv) (p0_16 inv) 847 2048 11 (3667403763622159013684,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1871_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1871 2048 :=
  closeLeaf inv (p0_23 inv) (p0_16 inv) 1871 2048 11 (24296618470345228684946,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_207_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 207 512 :=
  closeLeaf inv (p0_23 inv) (p0_16 inv) 207 512 9 (1196980801641003228275,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_463_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 463 512 :=
  closeLeaf inv (p0_2 inv) (p0_16 inv) 463 512 9 (891379051638806692532,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_47_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 47 128 :=
  closeLeaf inv (p0_23 inv) (p0_16 inv) 47 128 7 (121670258152830087755,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_111_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 111 128 :=
  closeLeaf inv (p0_18 inv) (p0_16 inv) 111 128 7 (95266247283366208856,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_31_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 31 64 :=
  closeLeaf inv (p0_4 inv) (p0_3 inv) 31 64 6 (17919586050780656234,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_63_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 63 128 :=
  closeLeaf inv (p0_10 inv) (p0_5 inv) 63 128 7 (54234126359049074147,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_127_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 127 128 :=
  closeLeaf inv (p0_21 inv) (p0_7 inv) 127 128 7 (36314540308268417918,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_79_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 79 512 :=
  halves 79 512 (c0_79_1024 inv) (c0_591_1024 inv)

private theorem c0_847_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 847 1024 :=
  halves 847 1024 (c0_847_2048 inv) (c0_1871_2048 inv)

private theorem c0_335_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 335 512 :=
  halves 335 512 (c0_335_1024 inv) (c0_847_1024 inv)

private theorem c0_79_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 79 256 :=
  halves 79 256 (c0_79_512 inv) (c0_335_512 inv)

private theorem c0_207_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 207 256 :=
  halves 207 256 (c0_207_512 inv) (c0_463_512 inv)

private theorem c0_79_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 79 128 :=
  halves 79 128 (c0_79_256 inv) (c0_207_256 inv)

private theorem c0_15_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 15 64 :=
  halves 15 64 (c0_15_128 inv) (c0_79_128 inv)

private theorem c0_47_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 47 64 :=
  halves 47 64 (c0_47_128 inv) (c0_111_128 inv)

private theorem c0_15_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 15 32 :=
  halves 15 32 (c0_15_64 inv) (c0_47_64 inv)

private theorem c0_63_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 63 64 :=
  halves 63 64 (c0_63_128 inv) (c0_127_128 inv)

private theorem c0_31_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 31 32 :=
  halves 31 32 (c0_31_64 inv) (c0_63_64 inv)

private theorem c0_15_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 15 16 :=
  halves 15 16 (c0_15_32 inv) (c0_31_32 inv)

private theorem c0_7_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7 8 :=
  halves 7 8 (c0_7_16 inv) (c0_15_16 inv)

private theorem c0_3_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3 4 :=
  halves 3 4 (c0_3_8 inv) (c0_7_8 inv)

private theorem c0_1_2 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1 2 :=
  halves 1 2 (c0_1_4 inv) (c0_3_4 inv)

private theorem c0_0_1 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 0 1 :=
  halves 0 1 (c0_0_2 inv) (c0_1_2 inv)

private theorem settle0 (u : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (room : Room P branch0 u) : Q P (value branch0 u) := by
  have test := c0_0_1 inv u
  simp only [Nat.one_mul,Nat.zero_add] at test
  have eq := test room
  rw [upper_value branch0 (by decide +kernel)] at eq
  exact eq

private def branch1 : Line := (523540656044822674,554652776685109248)

private theorem p1_0 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (425026145015469305,450283905890997363) :=
  ordinary inv branch1 branch1 (425026145015469305,450283905890997363) 32 (by decide +kernel)

private theorem p1_1 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (141675381671823101,150094635296999121) :=
  chain (p1_0 inv) (purchased inv branch1 (372019762,1207959552) (797058629263620,844424930131968) (425026145015469305,450283905890997363) (141675381671823101,150094635296999121) 75 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_2 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (103281353238759040196,109418989131512359209) :=
  chain (p1_1 inv) (flip (purchased inv branch1 (269733682,301989888) (1470797343730859862,1558201490605080576) (103281353238759040196,109418989131512359209) (141675381671823101,150094635296999121) 68 CollatzConjecture.Row314Shared54Coupons.wallet24 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p1_3 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (1275078435046407917,1350851717672992089) :=
  ordinary inv branch1 (upper branch1) (1275078435046407917,1350851717672992089) 32 (by decide +kernel)

private theorem p1_4 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (11475705915417671120,12157665459056928801) :=
  chain (p1_3 inv) (purchased inv branch1 (372019762,1207959552) (21520582990117748,22799473113563136) (1275078435046407917,1350851717672992089) (11475705915417671120,12157665459056928801) 75 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p1_5 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (1275078435046407904,1350851717672992089) :=
  chain (p1_4 inv) (flip (purchased inv branch1 (107067702322,154618822656) (1793381915843145,1899956092796928) (1275078435046407904,1350851717672992089) (11475705915417671120,12157665459056928801) 80 CollatzConjecture.Row314Shared54Coupons.wallet536 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p1_6 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (103281353238759040196,109418989131512359209) :=
  chain (p1_5 inv) (purchased inv branch1 (674009650,1207959552) (14347055326745165,15199648742375424) (1275078435046407904,1350851717672992089) (103281353238759040196,109418989131512359209) 76 CollatzConjecture.Row314Shared54Coupons.wallet13 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem c1_0_1 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 0 1 :=
  closeLeaf inv (p1_2 inv) (p1_6 inv) 0 1 0 (103281353238759040196,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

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
end CollatzConjecture.Row314B02H11Incidence8
