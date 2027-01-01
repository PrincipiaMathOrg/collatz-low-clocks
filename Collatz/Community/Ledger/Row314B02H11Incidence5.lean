import Collatz.Community.Ledger.Row314B02OddPaths
import Collatz.Community.Ledger.Row314B02Height11Called
import Collatz.Community.Ledger.Row314Common34F29
import Collatz.Community.Ledger.Row314Common34F38
import Collatz.Community.Ledger.Row314Exact30ComplementWallet069
import Collatz.Community.Ledger.Row314Exact30ComplementWallet091
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor024

namespace CollatzConjecture.Row314B02H11Incidence5
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def buyer : Line := (111705649190457490,246512345193381888)

private def branch0 : Line := (111705649190457490,246512345193381888)

private theorem p0_0 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (612130674284613218,1350851717672992089) :=
  ordinary inv branch0 branch0 (612130674284613218,1350851717672992089) 34 (by decide +kernel)

private theorem p0_1 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (22671506454985675,50031545098999707) :=
  ordinary inv branch0 (upper branch0) (22671506454985675,50031545098999707) 34 (by decide +kernel)

private theorem p0_2 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (446243261553483040876,984770902183611232881) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (269733682,301989888) (37235216396819165,82170781731127296) (446243261553483040876,984770902183611232881) (22671506454985675,50031545098999707) 59 CollatzConjecture.Row314Shared54Coupons.wallet24 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_3 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (16527528205684557056,36472996377170786403) :=
  chain (p0_1 inv) (purchased inv branch0 (363824434,603979776) (2179290214354299,4809263859892224) (22671506454985675,50031545098999707) (16527528205684557056,36472996377170786403) 67 CollatzConjecture.Row314Shared54Coupons.wallet36 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_4 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (49582584617053670953,109418989131512359209) :=
  chain (p0_1 inv) (purchased inv branch0 (152455474,603979776) (14710208946891522,32462531054272512) (22671506454985675,50031545098999707) (49582584617053670953,109418989131512359209) 65 CollatzConjecture.Row314Shared54Coupons.wallet93 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_5 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (49582584617053670540,109418989131512359209) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (184238198578,1236950581248) (90803758931429,200385994162176) (49582584617053670540,109418989131512359209) (22671506454985675,50031545098999707) 75 CollatzConjecture.Row314Exact30ComplementWallets.ray2184 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_6 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (16527528205684556834,36472996377170786403) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (269733682,301989888) (544822553588574,1202315964973056) (16527528205684556834,36472996377170786403) (22671506454985675,50031545098999707) 64 CollatzConjecture.Row314Shared54Coupons.wallet24 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_7 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (612130674284613217,1350851717672992089) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (975999538,1207959552) (52302965144503189,115422332637413376) (612130674284613217,1350851717672992089) (22671506454985675,50031545098999707) 71 CollatzConjecture.Row314Shared54Coupons.wallet35 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_8 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (22671506454985676,50031545098999707) :=
  chain (p0_0 inv) (flip (purchased inv branch0 (30384902962,57982058496) (3363102182645,7421703487488) (22671506454985676,50031545098999707) (612130674284613218,1350851717672992089) 69 CollatzConjecture.Row314Common34Coupons.wallet1226 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_9 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (612130674284613254,1350851717672992089) :=
  chain (p0_8 inv) (flip (purchased inv branch0 (269733682,301989888) (3030209667709,6687075336192) (612130674284613254,1350851717672992089) (22671506454985676,50031545098999707) 47 CollatzConjecture.Row314Shared54Coupons.wallet24 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_10 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (612130674284613104,1350851717672992089) :=
  chain (p0_8 inv) (flip (purchased inv branch0 (28965468466,77309411328) (53809634922328,118747255799808) (612130674284613104,1350851717672992089) (22671506454985676,50031545098999707) 75 CollatzConjecture.Row314Shared54Coupons.wallet21 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_11 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (16527528205684556603,36472996377170786403) :=
  chain (p0_8 inv) (purchased inv branch0 (412706098,603979776) (10331449905087049,22799473113563136) (22671506454985676,50031545098999707) (16527528205684556603,36472996377170786403) 74 CollatzConjecture.Row314Shared54Coupons.wallet73 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_12 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (612130674284613157,1350851717672992089) :=
  chain (p0_8 inv) (purchased inv branch0 (412706098,603979776) (4591755513372021,10133099161583616) (22671506454985676,50031545098999707) (612130674284613157,1350851717672992089) 76 CollatzConjecture.Row314Shared54Coupons.wallet73 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_13 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (49582584617053670129,109418989131512359209) :=
  chain (p0_1 inv) (purchased inv branch0 (454445362,603979776) (92983049145783447,205195258022068224) (22671506454985675,50031545098999707) (49582584617053670129,109418989131512359209) 74 CollatzConjecture.Row314Shared54Coupons.wallet0 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_14 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (204043558094871035,450283905890997363) :=
  chain (p0_10 inv) (flip (purchased inv branch0 (5431025458,14495514624) (53809634922328,118747255799808) (204043558094871035,450283905890997363) (612130674284613104,1350851717672992089) 71 CollatzConjecture.Row314Shared54Coupons.wallet200 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_15 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (16527528205684553807,36472996377170786403) :=
  chain (p0_10 inv) (purchased inv branch0 (70029874,1207959552) (726430071451433,1603087953297408) (612130674284613104,1350851717672992089) (16527528205684553807,36472996377170786403) 68 CollatzConjecture.Row314Shared54Coupons.wallet49 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_16 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (5509176068561519047,12157665459056928801) :=
  chain (p0_8 inv) (purchased inv branch0 (9757149490,38654705664) (1291431238135881,2849934139195392) (22671506454985676,50031545098999707) (5509176068561519047,12157665459056928801) 77 CollatzConjecture.Row314Shared54Coupons.wallet333 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_17 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (839685424258729,1853020188851841) :=
  chain (p0_16 inv) (flip (purchased inv branch0 (152455474,603979776) (1291431238135881,2849934139195392) (839685424258729,1853020188851841) (5509176068561519047,12157665459056928801) 71 CollatzConjecture.Row314Shared54Coupons.wallet93 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_18 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (204043558094871077,450283905890997363) :=
  chain (p0_17 inv) (purchased inv branch0 (454445362,603979776) (14365438424698,31701690482688) (839685424258729,1853020188851841) (204043558094871077,450283905890997363) 55 CollatzConjecture.Row314Shared54Coupons.wallet0 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_19 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (612130674284613224,1350851717672992089) :=
  chain (p0_17 inv) (flip (purchased inv branch0 (363824434,603979776) (13775266540116066,30399297484750848) (612130674284613224,1350851717672992089) (839685424258729,1853020188851841) 76 CollatzConjecture.Row314Shared54Coupons.wallet36 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_20 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (4016189353981347349589,8862938119652501095929) :=
  chain (p0_19 inv) (purchased inv branch0 (138768334642,309237645312) (327262644112668,722204136308736) (612130674284613224,1350851717672992089) (4016189353981347349589,8862938119652501095929) 59 CollatzConjecture.Row314Shared54Coupons.wallet107 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_21 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (49582584617053670954,109418989131512359209) :=
  chain (p0_1 inv) (purchased inv branch0 (44235629362,618475290624) (1261163318492,2783138807808) (22671506454985675,50031545098999707) (49582584617053670954,109418989131512359209) 71 CollatzConjecture.Row314B02Height11Called.wallet1 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_22 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (148747753851161011379,328256967394537077627) :=
  chain (p0_0 inv) (flip (purchased inv branch0 (217548082,4831838208) (12244681368992059,27021597764222976) (148747753851161011379,328256967394537077627) (612130674284613218,1350851717672992089) 82 CollatzConjecture.Row314Shared54Coupons.wallet590 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_23 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (49582584617053671203,109418989131512359209) :=
  chain (p0_8 inv) (flip (purchased inv branch0 (363824434,603979776) (1020390114082671,2251799813685248) (49582584617053671203,109418989131512359209) (22671506454985676,50031545098999707) 77 CollatzConjecture.Row314Shared54Coupons.wallet36 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_24 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (148747753851161006531,328256967394537077627) :=
  chain (p0_8 inv) (purchased inv branch0 (454445362,603979776) (146936176427904703,324259173170675712) (22671506454985676,50031545098999707) (148747753851161006531,328256967394537077627) 81 CollatzConjecture.Row314Shared54Coupons.wallet0 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_25 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (49582584617053662071,109418989131512359209) :=
  chain (p0_8 inv) (flip (purchased inv branch0 (797778226,3057647616) (32652483650645485,72057594037927936) (49582584617053662071,109418989131512359209) (22671506454985676,50031545098999707) 78 CollatzConjecture.Row314Shared54Coupons.wallet119 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_26 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (49582584617053670806,109418989131512359209) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (797778226,3057647616) (24489362737984118,54043195528445952) (49582584617053670806,109418989131512359209) (22671506454985675,50031545098999707) 76 CollatzConjecture.Row314Shared54Coupons.wallet119 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_27 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (204043558094871038,450283905890997363) :=
  chain (p0_1 inv) (purchased inv branch0 (372019762,1207959552) (65304967301290970,144115188075855872) (22671506454985675,50031545098999707) (204043558094871038,450283905890997363) 84 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_28 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (1836392022853839310,4052555153018976267) :=
  chain (p0_27 inv) (purchased inv branch0 (257504875570,309237645312) (71746179896437,158329674399744) (204043558094871038,450283905890997363) (1836392022853839310,4052555153018976267) 79 CollatzConjecture.Row314Shared54Coupons.wallet63 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_29 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (204043558094871034,450283905890997363) :=
  chain (p0_27 inv) (purchased inv branch0 (372019762,1207959552) (16326241825322742,36028797018963968) (204043558094871038,450283905890997363) (204043558094871034,450283905890997363) 82 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_30 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (49582584617053661401,109418989131512359209) :=
  chain (p0_10 inv) (purchased inv branch0 (975999538,1207959552) (12244681368992056,27021597764222976) (612130674284613104,1350851717672992089) (49582584617053661401,109418989131512359209) 80 CollatzConjecture.Row314Shared54Coupons.wallet35 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_31 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (1836392022853839299,4052555153018976267) :=
  chain (p0_29 inv) (purchased inv branch0 (363824434,603979776) (32652483650645484,72057594037927936) (204043558094871034,450283905890997363) (1836392022853839299,4052555153018976267) 82 CollatzConjecture.Row314Shared54Coupons.wallet36 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_32 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (5509176068561517962,12157665459056928801) :=
  chain (p0_27 inv) (purchased inv branch0 (4818878002,14495514624) (286984719585751,633318697598976) (204043558094871038,450283905890997363) (5509176068561517962,12157665459056928801) 75 CollatzConjecture.Row314Shared54Coupons.wallet106 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_33 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (49582584617053661660,109418989131512359209) :=
  chain (p0_32 inv) (flip (purchased inv branch0 (1414434610,14495514624) (2618101152901347,5777633090469888) (49582584617053661660,109418989131512359209) (5509176068561517962,12157665459056928801) 56 CollatzConjecture.Row314Shared54Coupons.wallet22 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_34 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (612130674284613107,1350851717672992089) :=
  chain (p0_33 inv) (flip (purchased inv branch0 (64302142258,57982058496) (1530585171124006,3377699720527872) (612130674284613107,1350851717672992089) (49582584617053661660,109418989131512359209) 81 CollatzConjecture.Row314Common34Coupons.wallet944 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_35 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (1338729784660448960143,2954312706550833698643) :=
  chain (p0_8 inv) (purchased inv branch0 (5505820185394,7421703487488) (15943595532541,35184372088832) (22671506454985676,50031545098999707) (1338729784660448960143,2954312706550833698643) 83 CollatzConjecture.Row314B02Height11Called.wallet0 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_36 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (1836392022853839454,4052555153018976267) :=
  chain (p0_35 inv) (purchased inv branch0 (161613874,301989888) (261219869205163898,576460752303423488) (1338729784660448960143,2954312706550833698643) (1836392022853839454,4052555153018976267) 84 CollatzConjecture.Row314Shared54Coupons.wallet28 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_37 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (1836392022853839452,4052555153018976267) :=
  chain (p0_36 inv) (purchased inv branch0 (578518066,1207959552) (6887633270058032,15199648742375424) (1836392022853839454,4052555153018976267) (1836392022853839452,4052555153018976267) 76 CollatzConjecture.Row314Shared54Coupons.wallet44 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_38 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (148747753851160984697,328256967394537077627) :=
  chain (p0_34 inv) (flip (purchased inv branch0 (161613874,301989888) (139474573718675147,307792887033102336) (148747753851160984697,328256967394537077627) (612130674284613107,1350851717672992089) 72 CollatzConjecture.Row314Shared54Coupons.wallet28 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_39 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (5509176068561519116,12157665459056928801) :=
  chain (p0_17 inv) (purchased inv branch0 (33142546738,38654705664) (3061170342248014,6755399441055744) (839685424258729,1853020188851841) (5509176068561519116,12157665459056928801) 83 CollatzConjecture.Row314Shared54Coupons.wallet18 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_40 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (612130674284613235,1350851717672992089) :=
  chain (p0_39 inv) (flip (purchased inv branch0 (45246726853426,118747255799808) (840775545661,1855425871872) (612130674284613235,1350851717672992089) (5509176068561519116,12157665459056928801) 78 CollatzConjecture.Row314Exact30ComplementWallets.ray1669 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_41 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (5509176068561519216,12157665459056928801) :=
  chain (p0_17 inv) (purchased inv branch0 (674009650,1207959552) (6887633270058033,15199648742375424) (839685424258729,1853020188851841) (5509176068561519216,12157665459056928801) 76 CollatzConjecture.Row314Shared54Coupons.wallet13 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_42 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (16527528205684557644,36472996377170786403) :=
  chain (p0_41 inv) (purchased inv branch0 (3999368242,4831838208) (6122340684496029,13510798882111488) (5509176068561519216,12157665459056928801) (16527528205684557644,36472996377170786403) 81 CollatzConjecture.Row314Shared54Coupons.wallet10 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_43 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (49582584617053670603,109418989131512359209) :=
  chain (p0_17 inv) (purchased inv branch0 (578518066,1207959552) (73468088213952354,162129586585337856) (839685424258729,1853020188851841) (49582584617053670603,109418989131512359209) 81 CollatzConjecture.Row314Shared54Coupons.wallet44 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_44 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (1836392022853839652,4052555153018976267) :=
  chain (p0_43 inv) (purchased inv branch0 (372019762,1207959552) (1721908317514508,3799912185593856) (49582584617053670603,109418989131512359209) (1836392022853839652,4052555153018976267) 74 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem c0_0_2 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 0 2 :=
  closeLeaf inv (p0_44 inv) (p0_7 inv) 0 2 1 (918196011426919826,4052555153018976267)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1 4 :=
  closeLeaf inv (p0_14 inv) (p0_34 inv) 1 4 2 (490745597989401299,1350851717672992089)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3 8 :=
  closeLeaf inv (p0_0 inv) (p0_7 inv) 3 8 3 (1749257185238846057,4052555153018976267)
    (by decide +kernel) (by decide +kernel)

private theorem c0_7_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7 128 :=
  closeLeaf inv (p0_10 inv) (p0_29 inv) 7 128 7 (19113644731350941624,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_71_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 71 512 :=
  closeLeaf inv (p0_40 inv) (p0_7 inv) 71 512 9 (5090059123017207797,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_327_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 327 1024 :=
  closeLeaf inv (p0_23 inv) (p0_3 inv) 327 1024 10 (944725571119905340409,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_839_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 839 1024 :=
  closeLeaf inv (p0_12 inv) (p0_27 inv) 839 1024 10 (9966592281462231233,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_199_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 199 256 :=
  closeLeaf inv (p0_30 inv) (p0_28 inv) 199 256 8 (2301745931204204511281,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_39_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 39 128 :=
  closeLeaf inv (p0_30 inv) (p0_28 inv) 39 128 7 (303533659739955633086,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_103_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 103 256 :=
  closeLeaf inv (p0_23 inv) (p0_2 inv) 103 256 8 (3581635998742925625971,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_231_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 231 256 :=
  closeLeaf inv (p0_10 inv) (p0_29 inv) 231 256 8 (890345006507686241207,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_23_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 23 256 :=
  closeLeaf inv (p0_15 inv) (p0_28 inv) 23 256 8 (30072882827834038163,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_151_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 151 2048 :=
  closeLeaf inv (p0_18 inv) (p0_7 inv) 151 2048 11 (24275170815637822139,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1175_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1175 32768 :=
  closeLeaf inv (p0_22 inv) (p0_6 inv) 1175 32768 15 (2861380502914765356911,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_17559_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 17559 65536 :=
  closeLeaf inv (p0_22 inv) (p0_5 inv) 17559 65536 16 (21372301020675510144296,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_50327_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 50327 65536 :=
  closeLeaf inv (p0_37 inv) (p0_28 inv) 50327 65536 16 (756241019248293395999,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_9367_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9367 16384 :=
  closeLeaf inv (p0_19 inv) (p0_3 inv) 9367 16384 14 (15201994181421928548512,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_5271_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5271 16384 :=
  closeLeaf inv (p0_10 inv) (p0_29 inv) 5271 16384 14 (2851596863894184242141,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_13463_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 13463 32768 :=
  closeLeaf inv (p0_20 inv) (p0_4 inv) 13463 32768 15 (98321389970225869667045,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)

private theorem c0_29847_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 29847 65536 :=
  closeLeaf inv (p0_14 inv) (p0_1 inv) 29847 65536 16 (49833345812879431748,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_62615_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 62615 65536 :=
  closeLeaf inv (p0_24 inv) (p0_31 inv) 62615 65536 16 (2822656690223161506494,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3223_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3223 4096 :=
  closeLeaf inv (p0_11 inv) (p0_13 inv) 3223 4096 12 (774990932861165157863,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_663_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 663 2048 :=
  closeLeaf inv (p0_42 inv) (p0_7 inv) 663 2048 11 (319018237992816274637,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1687_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1687 4096 :=
  closeLeaf inv (p0_18 inv) (p0_7 inv) 1687 4096 12 (405701844542310945539,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3735_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3735 16384 :=
  closeLeaf inv (p0_15 inv) (p0_29 inv) 3735 16384 14 (673565471725587421466,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_11927_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 11927 16384 :=
  closeLeaf inv (p0_0 inv) (p0_21 inv) 11927 16384 14 (6452165475003012812408,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_7831_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7831 8192 :=
  closeLeaf inv (p0_10 inv) (p0_38 inv) 7831 8192 13 (25418585670539325230276,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_407_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 407 2048 :=
  closeLeaf inv (p0_0 inv) (p0_26 inv) 407 2048 11 (587765625659594611553,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1431_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1431 2048 :=
  closeLeaf inv (p0_22 inv) (p0_6 inv) 1431 2048 11 (2064921978935011460870,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_919_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 919 1024 :=
  closeLeaf inv (p0_18 inv) (p0_7 inv) 919 1024 10 (98247689059059484166,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_87_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 87 512 :=
  closeLeaf inv (p0_9 inv) (p0_7 inv) 87 512 9 (2076613419934598291,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_343_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 343 1024 :=
  closeLeaf inv (p0_15 inv) (p0_28 inv) 343 1024 10 (990886707159762116693,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_855_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 855 2048 :=
  closeLeaf inv (p0_22 inv) (p0_6 inv) 855 2048 11 (3702064590652768449380,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1879_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1879 4096 :=
  closeLeaf inv (p0_14 inv) (p0_31 inv) 1879 4096 12 (16735665947487693410,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3927_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3927 4096 :=
  closeLeaf inv (p0_25 inv) (p0_29 inv) 3927 4096 12 (2832745295021920015490,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_215_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 215 256 :=
  closeLeaf inv (p0_18 inv) (p0_7 inv) 215 256 8 (10232059569397660982,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_55_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 55 64 :=
  closeLeaf inv (p0_10 inv) (p0_29 inv) 55 64 6 (94806671669534897156,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_15_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 15 32 :=
  closeLeaf inv (p0_30 inv) (p0_28 inv) 15 32 5 (52839606924679345298,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_31_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 31 32 :=
  closeLeaf inv (p0_10 inv) (p0_29 inv) 31 32 5 (35849700496811841635,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_327_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 327 512 :=
  halves 327 512 (c0_327_1024 inv) (c0_839_1024 inv)

private theorem c0_71_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 71 256 :=
  halves 71 256 (c0_71_512 inv) (c0_327_512 inv)

private theorem c0_71_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 71 128 :=
  halves 71 128 (c0_71_256 inv) (c0_199_256 inv)

private theorem c0_7_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7 64 :=
  halves 7 64 (c0_7_128 inv) (c0_71_128 inv)

private theorem c0_103_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 103 128 :=
  halves 103 128 (c0_103_256 inv) (c0_231_256 inv)

private theorem c0_39_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 39 64 :=
  halves 39 64 (c0_39_128 inv) (c0_103_128 inv)

private theorem c0_7_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7 32 :=
  halves 7 32 (c0_7_64 inv) (c0_39_64 inv)

private theorem c0_17559_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 17559 32768 :=
  halves 17559 32768 (c0_17559_65536 inv) (c0_50327_65536 inv)

private theorem c0_1175_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1175 16384 :=
  halves 1175 16384 (c0_1175_32768 inv) (c0_17559_32768 inv)

private theorem c0_1175_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1175 8192 :=
  halves 1175 8192 (c0_1175_16384 inv) (c0_9367_16384 inv)

private theorem c0_29847_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 29847 32768 :=
  halves 29847 32768 (c0_29847_65536 inv) (c0_62615_65536 inv)

private theorem c0_13463_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 13463 16384 :=
  halves 13463 16384 (c0_13463_32768 inv) (c0_29847_32768 inv)

private theorem c0_5271_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5271 8192 :=
  halves 5271 8192 (c0_5271_16384 inv) (c0_13463_16384 inv)

private theorem c0_1175_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1175 4096 :=
  halves 1175 4096 (c0_1175_8192 inv) (c0_5271_8192 inv)

private theorem c0_1175_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1175 2048 :=
  halves 1175 2048 (c0_1175_4096 inv) (c0_3223_4096 inv)

private theorem c0_151_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 151 1024 :=
  halves 151 1024 (c0_151_2048 inv) (c0_1175_2048 inv)

private theorem c0_3735_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3735 8192 :=
  halves 3735 8192 (c0_3735_16384 inv) (c0_11927_16384 inv)

private theorem c0_3735_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3735 4096 :=
  halves 3735 4096 (c0_3735_8192 inv) (c0_7831_8192 inv)

private theorem c0_1687_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1687 2048 :=
  halves 1687 2048 (c0_1687_4096 inv) (c0_3735_4096 inv)

private theorem c0_663_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 663 1024 :=
  halves 663 1024 (c0_663_2048 inv) (c0_1687_2048 inv)

private theorem c0_151_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 151 512 :=
  halves 151 512 (c0_151_1024 inv) (c0_663_1024 inv)

private theorem c0_407_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 407 1024 :=
  halves 407 1024 (c0_407_2048 inv) (c0_1431_2048 inv)

private theorem c0_407_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 407 512 :=
  halves 407 512 (c0_407_1024 inv) (c0_919_1024 inv)

private theorem c0_151_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 151 256 :=
  halves 151 256 (c0_151_512 inv) (c0_407_512 inv)

private theorem c0_23_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 23 128 :=
  halves 23 128 (c0_23_256 inv) (c0_151_256 inv)

private theorem c0_1879_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1879 2048 :=
  halves 1879 2048 (c0_1879_4096 inv) (c0_3927_4096 inv)

private theorem c0_855_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 855 1024 :=
  halves 855 1024 (c0_855_2048 inv) (c0_1879_2048 inv)

private theorem c0_343_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 343 512 :=
  halves 343 512 (c0_343_1024 inv) (c0_855_1024 inv)

private theorem c0_87_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 87 256 :=
  halves 87 256 (c0_87_512 inv) (c0_343_512 inv)

private theorem c0_87_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 87 128 :=
  halves 87 128 (c0_87_256 inv) (c0_215_256 inv)

private theorem c0_23_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 23 64 :=
  halves 23 64 (c0_23_128 inv) (c0_87_128 inv)

private theorem c0_23_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 23 32 :=
  halves 23 32 (c0_23_64 inv) (c0_55_64 inv)

private theorem c0_7_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7 16 :=
  halves 7 16 (c0_7_32 inv) (c0_23_32 inv)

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

theorem at_price (j : ℕ) {P : ℕ → Prop} (inv : Inv P) (room : Room P buyer j) :
    Q P (value buyer j) := by
  exact settle0 j inv room

#print axioms at_price
end CollatzConjecture.Row314B02H11Incidence5
