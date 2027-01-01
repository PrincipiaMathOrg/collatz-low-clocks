import Collatz.Community.Ledger.Row314B02OddPaths
import Collatz.Community.Ledger.Row314Common34F10
import Collatz.Community.Ledger.Row314Common34F16
import Collatz.Community.Ledger.Row314Common34F18
import Collatz.Community.Ledger.Row314Common34F19
import Collatz.Community.Ledger.Row314Common34F21
import Collatz.Community.Ledger.Row314Common34F29
import Collatz.Community.Ledger.Row314Common34F40
import Collatz.Community.Ledger.Row314Common34F5
import Collatz.Community.Ledger.Row314Exact30ComplementWallet006
import Collatz.Community.Ledger.Row314Exact62Wallet12
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor011
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor022
import Collatz.Community.Ledger.Row314Shared54Floor026

namespace CollatzConjecture.Row314B02H11Incidence3
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def buyer : Line := (247354644153946258,493024690386763776)

private def branch0 : Line := (247354644153946258,986049380773527552)

private theorem p0_0 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (12550624011068222,50031545098999707) :=
  ordinary inv branch0 branch0 (12550624011068222,50031545098999707) 36 (by decide +kernel)

private theorem p0_1 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (112955616099614000,450283905890997363) :=
  ordinary inv branch0 (upper branch0) (112955616099614000,450283905890997363) 36 (by decide +kernel)

private theorem p0_2 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (741101797229567439410,2954312706550833698643) :=
  chain (p0_0 inv) (purchased inv branch0 (214237057330,309237645312) (339306782104178,1352605460594688) (12550624011068222,50031545098999707) (741101797229567439410,2954312706550833698643) 71 CollatzConjecture.Row314Shared54Coupons.wallet190 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_3 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (27448214712206201441,109418989131512359209) :=
  chain (p0_0 inv) (purchased inv branch0 (14915418418,154618822656) (29788249732054,118747255799808) (12550624011068222,50031545098999707) (27448214712206201441,109418989131512359209) 76 CollatzConjecture.Row314Shared54Coupons.wallet314 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_4 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (3049801634689577912,12157665459056928801) :=
  chain (p0_0 inv) (purchased inv branch0 (372019762,1207959552) (858870292201202,3423782572130304) (12550624011068222,50031545098999707) (3049801634689577912,12157665459056928801) 58 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_5 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (338866848298841996,1350851717672992089) :=
  chain (p0_1 inv) (purchased inv branch0 (6246272818,14495514624) (3217130971061842,12824703626379264) (112955616099614000,450283905890997363) (338866848298841996,1350851717672992089) 73 CollatzConjecture.Row314Shared54Coupons.wallet37 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_6 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3049801634689577908,12157665459056928801) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (372019762,1207959552) (714917993569298,2849934139195392) (3049801634689577908,12157665459056928801) (112955616099614000,450283905890997363) 72 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_7 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (1016600544896525992,4052555153018976267) :=
  chain (p0_1 inv) (purchased inv branch0 (1876280905522,3710851743744) (63620021644533,253613523861504) (112955616099614000,450283905890997363) (1016600544896525992,4052555153018976267) 69 CollatzConjecture.Row314Common34Coupons.wallet931 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_8 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (4183541337022742,16677181699666569) :=
  chain (p0_7 inv) (flip (purchased inv branch0 (11078111026,14495514624) (3619272342444572,14427791579676672) (4183541337022742,16677181699666569) (1016600544896525992,4052555153018976267) 70 CollatzConjecture.Row314Shared54Coupons.wallet20 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_9 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (27448214712206201059,109418989131512359209) :=
  chain (p0_0 inv) (flip (purchased inv branch0 (161613874,301989888) (45754751588435091,182395784908505088) (27448214712206201059,109418989131512359209) (12550624011068222,50031545098999707) 76 CollatzConjecture.Row314Shared54Coupons.wallet28 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_10 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3049801634689577920,12157665459056928801) :=
  chain (p0_1 inv) (purchased inv branch0 (294156082,603979776) (5719343948554386,22799473113563136) (112955616099614000,450283905890997363) (3049801634689577920,12157665459056928801) 74 CollatzConjecture.Row314Shared54Coupons.wallet216 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_11 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (112955616099613997,450283905890997363) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (439051751218,173946175488) (7447062433011,29686813949952) (112955616099613997,450283905890997363) (112955616099614000,450283905890997363) 71 CollatzConjecture.Row314Exact30ComplementWallets.ray160 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_12 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (154945975445288,617673396283947) :=
  chain (p0_11 inv) (flip (purchased inv branch0 (81030578482,154618822656) (7447062433013,29686813949952) (154945975445288,617673396283947) (112955616099613997,450283905890997363) 74 CollatzConjecture.Row314Shared54Coupons.wallet19 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_13 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (37651872033204680,150094635296999121) :=
  chain (p0_12 inv) (flip (purchased inv branch0 (161613874,301989888) (3217130971061843,12824703626379264) (37651872033204680,150094635296999121) (154945975445288,617673396283947) 69 CollatzConjecture.Row314Shared54Coupons.wallet28 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_14 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3049801634689577945,12157665459056928801) :=
  chain (p0_12 inv) (purchased inv branch0 (372019762,1207959552) (26478444206270,105553116266496) (154945975445288,617673396283947) (3049801634689577945,12157665459056928801) 72 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_15 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (338866848298841953,1350851717672992089) :=
  chain (p0_12 inv) (flip (purchased inv branch0 (161613874,301989888) (452409042805571,1803473947459584) (338866848298841953,1350851717672992089) (154945975445288,617673396283947) 63 CollatzConjecture.Row314Shared54Coupons.wallet28 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_16 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (4183541337022730,16677181699666569) :=
  chain (p0_12 inv) (flip (purchased inv branch0 (22126097912626,29686813949952) (8826148068756,35184372088832) (4183541337022730,16677181699666569) (154945975445288,617673396283947) 85 CollatzConjecture.Row314Common34Coupons.wallet615 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_17 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (37651872033204686,150094635296999121) :=
  chain (p0_8 inv) (flip (purchased inv branch0 (18347083570,38654705664) (39717666309405,158329674399744) (37651872033204686,150094635296999121) (4183541337022742,16677181699666569) 76 CollatzConjecture.Row314Shared54Coupons.wallet38 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_18 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (27448214712206201362,109418989131512359209) :=
  chain (p0_8 inv) (purchased inv branch0 (152455474,603979776) (2859671974277193,11399736556781568) (4183541337022742,16677181699666569) (27448214712206201362,109418989131512359209) 73 CollatzConjecture.Row314Shared54Coupons.wallet93 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_19 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (247033932409855800785,984770902183611232881) :=
  chain (p0_8 inv) (purchased inv branch0 (578518066,1207959552) (11438687897108772,45598946227126272) (4183541337022742,16677181699666569) (247033932409855800785,984770902183611232881) 76 CollatzConjecture.Row314Shared54Coupons.wallet44 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_20 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (37651872033204665,150094635296999121) :=
  chain (p0_8 inv) (flip (purchased inv branch0 (13894730290,38654705664) (635482660950487,2533274790395904) (37651872033204665,150094635296999121) (4183541337022742,16677181699666569) 80 CollatzConjecture.Row314Shared54Coupons.wallet40 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_21 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (12550624011068227,50031545098999707) :=
  chain (p0_17 inv) (purchased inv branch0 (6259232818,38654705664) (44682374598081,178120883699712) (37651872033204686,150094635296999121) (12550624011068227,50031545098999707) 73 CollatzConjecture.Row314Shared54Coupons.wallet67 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_22 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (1016600544896526352,4052555153018976267) :=
  chain (p0_17 inv) (purchased inv branch0 (372019762,1207959552) (2859671974277194,11399736556781568) (37651872033204686,150094635296999121) (1016600544896526352,4052555153018976267) 74 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_23 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (338866848298841978,1350851717672992089) :=
  chain (p0_20 inv) (purchased inv branch0 (35092661554,38654705664) (423655107300324,1688849860263936) (37651872033204665,150094635296999121) (338866848298841978,1350851717672992089) 81 CollatzConjecture.Row314Common34Coupons.wallet174 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_24 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (27448214712206200136,109418989131512359209) :=
  chain (p0_20 inv) (flip (purchased inv branch0 (401573170,1207959552) (7625791931405848,30399297484750848) (27448214712206200136,109418989131512359209) (37651872033204665,150094635296999121) 77 CollatzConjecture.Row314Shared54Coupons.wallet111 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_25 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (9149404904068733365,36472996377170786403) :=
  chain (p0_20 inv) (flip (purchased inv branch0 (161613874,301989888) (130293804328004611,519400496868360192) (9149404904068733365,36472996377170786403) (37651872033204665,150094635296999121) 68 CollatzConjecture.Row314Shared54Coupons.wallet28 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_26 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (27448214712206200067,109418989131512359209) :=
  chain (p0_20 inv) (purchased inv branch0 (55578919474,154618822656) (635482660950487,2533274790395904) (37651872033204665,150094635296999121) (27448214712206200067,109418989131512359209) 82 CollatzConjecture.Row314Shared54Coupons.wallet645 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_27 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (247033932409855798226,984770902183611232881) :=
  chain (p0_20 inv) (flip (purchased inv branch0 (11984080690,28991029248) (2541930643801949,10133099161583616) (247033932409855798226,984770902183611232881) (37651872033204665,150094635296999121) 80 CollatzConjecture.Row314Shared54Coupons.wallet144 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_28 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (247033932409855796734,984770902183611232881) :=
  chain (p0_20 inv) (purchased inv branch0 (3999368242,4831838208) (12868523884247368,51298814505517056) (37651872033204665,150094635296999121) (247033932409855796734,984770902183611232881) 75 CollatzConjecture.Row314Shared54Coupons.wallet10 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_29 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (112955616099614026,450283905890997363) :=
  chain (p0_13 inv) (purchased inv branch0 (37674436402,38654705664) (2859671974277193,11399736556781568) (37651872033204680,150094635296999121) (112955616099614026,450283905890997363) 79 CollatzConjecture.Row314Shared54Coupons.wallet3 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_30 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (9149404904068732724,36472996377170786403) :=
  chain (p0_15 inv) (purchased inv branch0 (39270972466,77309411328) (1694620429201299,6755399441055744) (338866848298841953,1350851717672992089) (9149404904068732724,36472996377170786403) 84 CollatzConjecture.Row314Shared54Coupons.wallet267 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_31 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (247033932409855783072,984770902183611232881) :=
  chain (p0_15 inv) (purchased inv branch0 (256232300338,309237645312) (158870665237621,633318697598976) (338866848298841953,1350851717672992089) (247033932409855783072,984770902183611232881) 81 CollatzConjecture.Row314Common34Coupons.wallet701 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_32 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (9149404904068732694,36472996377170786403) :=
  chain (p0_15 inv) (purchased inv branch0 (372019762,1207959552) (36645132467251294,146081389744226304) (338866848298841953,1350851717672992089) (9149404904068732694,36472996377170786403) 65 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_33 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (27448214712206198075,109418989131512359209) :=
  chain (p0_15 inv) (purchased inv branch0 (729231922,2415919104) (678613564208357,2705210921189376) (338866848298841953,1350851717672992089) (27448214712206198075,109418989131512359209) 65 CollatzConjecture.Row314Shared54Coupons.wallet109 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_34 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (82344644136618604337,328256967394537077627) :=
  chain (p0_14 inv) (flip (purchased inv branch0 (7563227698,24461180928) (141218369100108,562949953421312) (82344644136618604337,328256967394537077627) (3049801634689577945,12157665459056928801) 74 CollatzConjecture.Row314Shared54Coupons.wallet220 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_35 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (27448214712206200327,109418989131512359209) :=
  chain (p0_8 inv) (flip (purchased inv branch0 (43265106226,82556485632) (476611995712865,1899956092796928) (27448214712206200327,109418989131512359209) (4183541337022742,16677181699666569) 68 CollatzConjecture.Row314Common34Coupons.wallet580 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_36 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (9149404904068733459,36472996377170786403) :=
  chain (p0_35 inv) (flip (purchased inv branch0 (81030578482,154618822656) (476611995712865,1899956092796928) (9149404904068733459,36472996377170786403) (27448214712206200327,109418989131512359209) 80 CollatzConjecture.Row314Shared54Coupons.wallet19 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_37 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (1016600544896525977,4052555153018976267) :=
  chain (p0_18 inv) (purchased inv branch0 (70029874,1207959552) (68632127382652638,273593677362757632) (27448214712206201362,109418989131512359209) (1016600544896525977,4052555153018976267) 77 CollatzConjecture.Row314Shared54Coupons.wallet49 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_38 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (27448214712206200406,109418989131512359209) :=
  chain (p0_0 inv) (purchased inv branch0 (414337330,8153726976) (953223991425731,3799912185593856) (12550624011068222,50031545098999707) (27448214712206200406,109418989131512359209) 72 CollatzConjecture.Row314Shared54Coupons.wallet71 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_39 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (338866848298841977,1350851717672992089) :=
  chain (p0_0 inv) (purchased inv branch0 (210370876210,463856467968) (211827553650162,844424930131968) (12550624011068222,50031545098999707) (338866848298841977,1350851717672992089) 82 CollatzConjecture.Row314Common34Coupons.wallet526 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_40 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (1016600544896525914,4052555153018976267) :=
  chain (p0_0 inv) (purchased inv branch0 (372019762,1207959552) (4825696456592763,19237055439568896) (12550624011068222,50031545098999707) (1016600544896525914,4052555153018976267) 70 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_41 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (3049801634689577722,12157665459056928801) :=
  chain (p0_0 inv) (purchased inv branch0 (70029874,1207959552) (2859671974277193,11399736556781568) (12550624011068222,50031545098999707) (3049801634689577722,12157665459056928801) 74 CollatzConjecture.Row314Shared54Coupons.wallet49 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_42 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (12550624011068221,50031545098999707) :=
  chain (p0_0 inv) (flip (purchased inv branch0 (47681708338,48922361856) (3389240858402598,13510798882111488) (12550624011068221,50031545098999707) (12550624011068222,50031545098999707) 78 CollatzConjecture.Row314Shared54Coupons.wallet222 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_43 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (3049801634689577561,12157665459056928801) :=
  chain (p0_0 inv) (purchased inv branch0 (363824434,603979776) (102948191073978944,410390516044136448) (12550624011068222,50031545098999707) (3049801634689577561,12157665459056928801) 75 CollatzConjecture.Row314Shared54Coupons.wallet36 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_44 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3049801634689577921,12157665459056928801) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (363824434,603979776) (30503167725623394,121597189939003392) (3049801634689577921,12157665459056928801) (112955616099614000,450283905890997363) 78 CollatzConjecture.Row314Shared54Coupons.wallet36 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_45 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3049801634689577891,12157665459056928801) :=
  chain (p0_11 inv) (purchased inv branch0 (825412402,1207959552) (1694620429201299,6755399441055744) (112955616099613997,450283905890997363) (3049801634689577891,12157665459056928801) 78 CollatzConjecture.Row314Shared54Coupons.wallet33 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_46 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3049801634689577882,12157665459056928801) :=
  chain (p0_11 inv) (purchased inv branch0 (104871481138,154618822656) (1694620429201299,6755399441055744) (112955616099613997,450283905890997363) (3049801634689577882,12157665459056928801) 85 CollatzConjecture.Row314Common34Coupons.wallet1286 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_47 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (27448214712206200132,109418989131512359209) :=
  chain (p0_39 inv) (purchased inv branch0 (360044614450,463856467968) (45291988065297,180551034077184) (338866848298841977,1350851717672992089) (27448214712206200132,109418989131512359209) 56 CollatzConjecture.Row314Exact62Coupons.wallet307 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_48 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (9149404904068733374,36472996377170786403) :=
  chain (p0_39 inv) (flip (purchased inv branch0 (418242331954,618475290624) (339306782104178,1352605460594688) (9149404904068733374,36472996377170786403) (338866848298841977,1350851717672992089) 72 CollatzConjecture.Row314Shared54Coupons.wallet624 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_49 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (247033932409855800782,984770902183611232881) :=
  chain (p0_39 inv) (purchased inv branch0 (674009650,1207959552) (19302785826371053,76948221758275584) (338866848298841977,1350851717672992089) (247033932409855800782,984770902183611232881) 72 CollatzConjecture.Row314Shared54Coupons.wallet13 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_50 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (741101797229567402069,2954312706550833698643) :=
  chain (p0_39 inv) (purchased inv branch0 (352477679410,1855425871872) (59576499464108,237494511599616) (338866848298841977,1350851717672992089) (741101797229567402069,2954312706550833698643) 79 CollatzConjecture.Row314Shared54Coupons.wallet625 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_51 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (27448214712206199635,109418989131512359209) :=
  chain (p0_40 inv) (flip (purchased inv branch0 (12412746802,38654705664) (12566917855710,50096498540544) (27448214712206199635,109418989131512359209) (1016600544896525914,4052555153018976267) 68 CollatzConjecture.Row314Common34Coupons.wallet338 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_52 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (3049801634689577291,12157665459056928801) :=
  chain (p0_0 inv) (purchased inv branch0 (210370876210,463856467968) (39717666309405,158329674399744) (12550624011068222,50031545098999707) (3049801634689577291,12157665459056928801) 78 CollatzConjecture.Row314Common34Coupons.wallet526 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_53 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (338866848298841939,1350851717672992089) :=
  chain (p0_52 inv) (flip (purchased inv branch0 (100590856498,309237645312) (603212057074095,2404631929946112) (338866848298841939,1350851717672992089) (3049801634689577291,12157665459056928801) 75 CollatzConjecture.Row314Shared54Coupons.wallet14 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_54 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (37651872033204664,150094635296999121) :=
  chain (p0_41 inv) (flip (purchased inv branch0 (69384183346,154618822656) (211827553650162,844424930131968) (37651872033204664,150094635296999121) (3049801634689577722,12157665459056928801) 82 CollatzConjecture.Row314Shared54Coupons.wallet170 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_55 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (9149404904068730773,36472996377170786403) :=
  chain (p0_0 inv) (flip (purchased inv branch0 (104076250930,231928233984) (39717666309405,158329674399744) (9149404904068730773,36472996377170786403) (12550624011068222,50031545098999707) 77 CollatzConjecture.Row314Shared54Coupons.wallet337 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_56 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (112955616099613961,450283905890997363) :=
  chain (p0_55 inv) (flip (purchased inv branch0 (107067702322,154618822656) (238305997856432,949978046398464) (112955616099613961,450283905890997363) (9149404904068730773,36472996377170786403) 79 CollatzConjecture.Row314Shared54Coupons.wallet536 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_57 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (9149404904068732790,36472996377170786403) :=
  chain (p0_0 inv) (purchased inv branch0 (282956534578,309237645312) (79435332618810,316659348799488) (12550624011068222,50031545098999707) (9149404904068732790,36472996377170786403) 80 CollatzConjecture.Row314Shared54Coupons.wallet65 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_58 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (1016600544896525867,4052555153018976267) :=
  chain (p0_57 inv) (flip (purchased inv branch0 (412706098,603979776) (15251583862811695,60798594969501696) (1016600544896525867,4052555153018976267) (9149404904068732790,36472996377170786403) 77 CollatzConjecture.Row314Shared54Coupons.wallet73 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_59 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (9149404904068732789,36472996377170786403) :=
  chain (p0_57 inv) (purchased inv branch0 (797778226,3057647616) (14477089369778289,57711166318706688) (9149404904068732790,36472996377170786403) (9149404904068732789,36472996377170786403) 65 CollatzConjecture.Row314Shared54Coupons.wallet119 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem c0_0_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 0 16 :=
  closeLeaf inv (p0_42 inv) (p0_1 inv) 0 16 4 (7059726006225875,450283905890997363)
    (by decide +kernel) (by decide +kernel)

private theorem c0_8_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 8 128 :=
  closeLeaf inv (p0_4 inv) (p0_37 inv) 8 128 7 (2351041999386211133,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_72_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 72 512 :=
  closeLeaf inv (p0_49 inv) (p0_19 inv) 72 512 9 (11256237597773474668019,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_328_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 328 512 :=
  closeLeaf inv (p0_48 inv) (p0_25 inv) 328 512 9 (631351347360613945676,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_200_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 200 1024 :=
  closeLeaf inv (p0_49 inv) (p0_19 inv) 200 1024 10 (46796772550487403200789,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)

private theorem c0_712_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 712 1024 :=
  closeLeaf inv (p0_0 inv) (p0_22 inv) 712 1024 10 (8456355086409397349,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_456_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 456 512 :=
  closeLeaf inv (p0_0 inv) (p0_29 inv) 456 512 9 (10833877443290330297,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_40_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 40 64 :=
  closeLeaf inv (p0_4 inv) (p0_10 inv) 40 64 6 (22938582187357815467,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_24_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 24 512 :=
  closeLeaf inv (p0_0 inv) (p0_16 inv) 24 512 9 (21327674526335060,450283905890997363)
    (by decide +kernel) (by decide +kernel)

private theorem c0_280_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 280 512 :=
  closeLeaf inv (p0_0 inv) (p0_13 inv) 280 512 9 (739408882415501225,1350851717672992089)
    (by decide +kernel) (by decide +kernel)

private theorem c0_152_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 152 256 :=
  closeLeaf inv (p0_0 inv) (p0_21 inv) 152 256 8 (803391905994506405,1350851717672992089)
    (by decide +kernel) (by decide +kernel)

private theorem c0_88_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 88 128 :=
  closeLeaf inv (p0_4 inv) (p0_10 inv) 88 128 7 (75439994205353857904,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_56_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 56 512 :=
  closeLeaf inv (p0_0 inv) (p0_20 inv) 56 512 9 (445233767800701557,4052555153018976267)
    (by decide +kernel) (by decide +kernel)

private theorem c0_312_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 312 4096 :=
  closeLeaf inv (p0_4 inv) (p0_10 inv) 312 4096 12 (2026948241252394319511,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2360_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2360 16384 :=
  closeLeaf inv (p0_0 inv) (p0_16 inv) 2360 16384 14 (5254237112733589151,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_10552_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 10552 16384 :=
  closeLeaf inv (p0_0 inv) (p0_21 inv) 10552 16384 14 (70472205903956947058,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_6456_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6456 8192 :=
  closeLeaf inv (p0_43 inv) (p0_31 inv) 6456 8192 13 (20955084889844324625500,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1336_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1336 2048 :=
  closeLeaf inv (p0_48 inv) (p0_25 inv) 1336 2048 11 (1927589295775948920308,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_824_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 824 1024 :=
  closeLeaf inv (p0_40 inv) (p0_27 inv) 824 1024 10 (7134066714829442973857,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_184_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 184 1024 :=
  closeLeaf inv (p0_4 inv) (p0_18 inv) 184 1024 10 (177192265560736643225,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_696_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 696 16384 :=
  closeLeaf inv (p0_4 inv) (p0_14 inv) 696 16384 14 (376637465617055021063,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_8888_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 8888 16384 :=
  closeLeaf inv (p0_39 inv) (p0_1 inv) 8888 16384 14 (178078019460863169224,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_4792_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4792 8192 :=
  closeLeaf inv (p0_43 inv) (p0_30 inv) 4792 8192 13 (5184743991060360590057,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2744_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2744 8192 :=
  closeLeaf inv (p0_4 inv) (p0_14 inv) 2744 8192 13 (989669820382411772036,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_6840_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6840 8192 :=
  closeLeaf inv (p0_39 inv) (p0_1 inv) 6840 8192 13 (91363932357697356347,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1720_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1720 2048 :=
  closeLeaf inv (p0_0 inv) (p0_20 inv) 1720 2048 11 (30636085534002842456,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_440_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 440 512 :=
  closeLeaf inv (p0_4 inv) (p0_10 inv) 440 512 9 (846769982213278902890,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_120_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 120 128 :=
  closeLeaf inv (p0_39 inv) (p0_23 inv) 120 128 7 (34264913829410649233,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_4_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4 8 :=
  closeLeaf inv (p0_42 inv) (p0_20 inv) 4 8 3 (239261404957950431,450283905890997363)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2 32 :=
  closeLeaf inv (p0_51 inv) (p0_28 inv) 2 32 5 (69267991774283695703,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_18_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 18 32 :=
  closeLeaf inv (p0_0 inv) (p0_29 inv) 18 32 5 (256814560066798955,450283905890997363)
    (by decide +kernel) (by decide +kernel)

private theorem c0_10_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 10 16 :=
  closeLeaf inv (p0_42 inv) (p0_20 inv) 10 16 4 (865461501564297680,1350851717672992089)
    (by decide +kernel) (by decide +kernel)

private theorem c0_6_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6 64 :=
  closeLeaf inv (p0_0 inv) (p0_8 inv) 6 64 6 (14659682559612491,150094635296999121)
    (by decide +kernel) (by decide +kernel)

private theorem c0_38_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 38 64 :=
  closeLeaf inv (p0_0 inv) (p0_16 inv) 38 64 6 (29902333402704017,50031545098999707)
    (by decide +kernel) (by decide +kernel)

private theorem c0_22_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 22 32 :=
  closeLeaf inv (p0_0 inv) (p0_21 inv) 22 32 5 (104366682767724542,150094635296999121)
    (by decide +kernel) (by decide +kernel)

private theorem c0_14_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 14 64 :=
  closeLeaf inv (p0_42 inv) (p0_5 inv) 14 64 6 (902380823236909277,4052555153018976267)
    (by decide +kernel) (by decide +kernel)

private theorem c0_46_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 46 1024 :=
  closeLeaf inv (p0_4 inv) (p0_6 inv) 46 1024 10 (133436998338445232003,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_558_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 558 1024 :=
  closeLeaf inv (p0_40 inv) (p0_46 inv) 558 1024 10 (59651605615328225234,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_302_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 302 512 :=
  closeLeaf inv (p0_9 inv) (p0_45 inv) 302 512 9 (1744030349952307313318,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_174_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 174 512 :=
  closeLeaf inv (p0_47 inv) (p0_24 inv) 174 512 9 (3016356519943796665826,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_430_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 430 512 :=
  closeLeaf inv (p0_4 inv) (p0_6 inv) 430 512 9 (827536175530005245996,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_110_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 110 128 :=
  closeLeaf inv (p0_0 inv) (p0_21 inv) 110 128 7 (1163535592127562281,1350851717672992089)
    (by decide +kernel) (by decide +kernel)

private theorem c0_30_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 30 32 :=
  closeLeaf inv (p0_42 inv) (p0_20 inv) 30 32 5 (3831039222983306687,4052555153018976267)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1 16 :=
  closeLeaf inv (p0_39 inv) (p0_23 inv) 1 16 4 (950466693359156663,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_9_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9 128 :=
  closeLeaf inv (p0_0 inv) (p0_29 inv) 9 128 7 (97629158651216960,1350851717672992089)
    (by decide +kernel) (by decide +kernel)

private theorem c0_73_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 73 256 :=
  closeLeaf inv (p0_50 inv) (p0_26 inv) 73 256 8 (845335661622814169543,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_201_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 201 4096 :=
  closeLeaf inv (p0_41 inv) (p0_26 inv) 201 4096 12 (48385250310379812893,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2249_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2249 16384 :=
  closeLeaf inv (p0_3 inv) (p0_34 inv) 2249 16384 14 (10950606703394254944065,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_10441_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 10441 16384 :=
  closeLeaf inv (p0_2 inv) (p0_34 inv) 10441 16384 14 (152501484725491529627237,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)

private theorem c0_6345_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6345 8192 :=
  closeLeaf inv (p0_41 inv) (p0_15 inv) 6345 8192 13 (254256933930966110369,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1225_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1225 2048 :=
  closeLeaf inv (p0_39 inv) (p0_44 inv) 1225 2048 11 (65461772412507249137,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_713_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 713 1024 :=
  closeLeaf inv (p0_39 inv) (p0_45 inv) 713 1024 10 (76214050259258318669,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_457_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 457 512 :=
  closeLeaf inv (p0_43 inv) (p0_32 inv) 457 512 9 (2638402360724532358649,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_41_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 41 128 :=
  closeLeaf inv (p0_43 inv) (p0_32 inv) 41 128 7 (105788127400879990445,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_105_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 105 256 :=
  closeLeaf inv (p0_53 inv) (p0_15 inv) 105 256 8 (4998455761076824616,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_233_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 233 256 :=
  closeLeaf inv (p0_9 inv) (p0_45 inv) 233 256 8 (897260367739028410433,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_25_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 25 32 :=
  closeLeaf inv (p0_59 inv) (p0_15 inv) 25 32 5 (28780447322916824777,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_5_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5 32 :=
  closeLeaf inv (p0_39 inv) (p0_23 inv) 5 32 5 (5984824587185083295,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_21_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 21 32 :=
  closeLeaf inv (p0_9 inv) (p0_45 inv) 21 32 5 (72663968327311429514,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_13_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 13 128 :=
  closeLeaf inv (p0_43 inv) (p0_33 inv) 13 128 7 (33981915783325004714,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_77_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 77 256 :=
  closeLeaf inv (p0_39 inv) (p0_23 inv) 77 256 8 (297165599220890315369,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_205_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 205 1024 :=
  closeLeaf inv (p0_58 inv) (p0_15 inv) 205 1024 10 (197387762578173982937,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_717_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 717 1024 :=
  closeLeaf inv (p0_38 inv) (p0_36 inv) 717 1024 10 (6207958923029816394545,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_461_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 461 1024 :=
  closeLeaf inv (p0_56 inv) (p0_20 inv) 461 1024 10 (5476302322519466558,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_973_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 973 1024 :=
  closeLeaf inv (p0_0 inv) (p0_17 inv) 973 1024 10 (11555135052047930960,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_45_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 45 128 :=
  closeLeaf inv (p0_58 inv) (p0_15 inv) 45 128 7 (12894017514662141570,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_109_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 109 128 :=
  closeLeaf inv (p0_39 inv) (p0_23 inv) 109 128 7 (280174641329227812986,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_29_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 29 32 :=
  closeLeaf inv (p0_54 inv) (p0_20 inv) 29 32 5 (1234798958150487893,1350851717672992089)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3 4 :=
  closeLeaf inv (p0_42 inv) (p0_20 inv) 3 4 2 (121983944481050507,150094635296999121)
    (by decide +kernel) (by decide +kernel)

private theorem c0_72_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 72 256 :=
  halves 72 256 (c0_72_512 inv) (c0_328_512 inv)

private theorem c0_200_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 200 512 :=
  halves 200 512 (c0_200_1024 inv) (c0_712_1024 inv)

private theorem c0_200_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 200 256 :=
  halves 200 256 (c0_200_512 inv) (c0_456_512 inv)

private theorem c0_72_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 72 128 :=
  halves 72 128 (c0_72_256 inv) (c0_200_256 inv)

private theorem c0_8_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 8 64 :=
  halves 8 64 (c0_8_128 inv) (c0_72_128 inv)

private theorem c0_8_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 8 32 :=
  halves 8 32 (c0_8_64 inv) (c0_40_64 inv)

private theorem c0_24_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 24 256 :=
  halves 24 256 (c0_24_512 inv) (c0_280_512 inv)

private theorem c0_24_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 24 128 :=
  halves 24 128 (c0_24_256 inv) (c0_152_256 inv)

private theorem c0_24_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 24 64 :=
  halves 24 64 (c0_24_128 inv) (c0_88_128 inv)

private theorem c0_2360_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2360 8192 :=
  halves 2360 8192 (c0_2360_16384 inv) (c0_10552_16384 inv)

private theorem c0_2360_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2360 4096 :=
  halves 2360 4096 (c0_2360_8192 inv) (c0_6456_8192 inv)

private theorem c0_312_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 312 2048 :=
  halves 312 2048 (c0_312_4096 inv) (c0_2360_4096 inv)

private theorem c0_312_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 312 1024 :=
  halves 312 1024 (c0_312_2048 inv) (c0_1336_2048 inv)

private theorem c0_312_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 312 512 :=
  halves 312 512 (c0_312_1024 inv) (c0_824_1024 inv)

private theorem c0_56_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 56 256 :=
  halves 56 256 (c0_56_512 inv) (c0_312_512 inv)

private theorem c0_696_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 696 8192 :=
  halves 696 8192 (c0_696_16384 inv) (c0_8888_16384 inv)

private theorem c0_696_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 696 4096 :=
  halves 696 4096 (c0_696_8192 inv) (c0_4792_8192 inv)

private theorem c0_2744_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2744 4096 :=
  halves 2744 4096 (c0_2744_8192 inv) (c0_6840_8192 inv)

private theorem c0_696_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 696 2048 :=
  halves 696 2048 (c0_696_4096 inv) (c0_2744_4096 inv)

private theorem c0_696_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 696 1024 :=
  halves 696 1024 (c0_696_2048 inv) (c0_1720_2048 inv)

private theorem c0_184_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 184 512 :=
  halves 184 512 (c0_184_1024 inv) (c0_696_1024 inv)

private theorem c0_184_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 184 256 :=
  halves 184 256 (c0_184_512 inv) (c0_440_512 inv)

private theorem c0_56_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 56 128 :=
  halves 56 128 (c0_56_256 inv) (c0_184_256 inv)

private theorem c0_56_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 56 64 :=
  halves 56 64 (c0_56_128 inv) (c0_120_128 inv)

private theorem c0_24_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 24 32 :=
  halves 24 32 (c0_24_64 inv) (c0_56_64 inv)

private theorem c0_8_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 8 16 :=
  halves 8 16 (c0_8_32 inv) (c0_24_32 inv)

private theorem c0_0_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 0 8 :=
  halves 0 8 (c0_0_16 inv) (c0_8_16 inv)

private theorem c0_0_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 0 4 :=
  halves 0 4 (c0_0_8 inv) (c0_4_8 inv)

private theorem c0_2_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2 16 :=
  halves 2 16 (c0_2_32 inv) (c0_18_32 inv)

private theorem c0_2_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2 8 :=
  halves 2 8 (c0_2_16 inv) (c0_10_16 inv)

private theorem c0_6_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6 32 :=
  halves 6 32 (c0_6_64 inv) (c0_38_64 inv)

private theorem c0_6_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6 16 :=
  halves 6 16 (c0_6_32 inv) (c0_22_32 inv)

private theorem c0_46_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 46 512 :=
  halves 46 512 (c0_46_1024 inv) (c0_558_1024 inv)

private theorem c0_46_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 46 256 :=
  halves 46 256 (c0_46_512 inv) (c0_302_512 inv)

private theorem c0_174_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 174 256 :=
  halves 174 256 (c0_174_512 inv) (c0_430_512 inv)

private theorem c0_46_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 46 128 :=
  halves 46 128 (c0_46_256 inv) (c0_174_256 inv)

private theorem c0_46_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 46 64 :=
  halves 46 64 (c0_46_128 inv) (c0_110_128 inv)

private theorem c0_14_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 14 32 :=
  halves 14 32 (c0_14_64 inv) (c0_46_64 inv)

private theorem c0_14_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 14 16 :=
  halves 14 16 (c0_14_32 inv) (c0_30_32 inv)

private theorem c0_6_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6 8 :=
  halves 6 8 (c0_6_16 inv) (c0_14_16 inv)

private theorem c0_2_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2 4 :=
  halves 2 4 (c0_2_8 inv) (c0_6_8 inv)

private theorem c0_0_2 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 0 2 :=
  halves 0 2 (c0_0_4 inv) (c0_2_4 inv)

private theorem c0_2249_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2249 8192 :=
  halves 2249 8192 (c0_2249_16384 inv) (c0_10441_16384 inv)

private theorem c0_2249_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2249 4096 :=
  halves 2249 4096 (c0_2249_8192 inv) (c0_6345_8192 inv)

private theorem c0_201_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 201 2048 :=
  halves 201 2048 (c0_201_4096 inv) (c0_2249_4096 inv)

private theorem c0_201_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 201 1024 :=
  halves 201 1024 (c0_201_2048 inv) (c0_1225_2048 inv)

private theorem c0_201_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 201 512 :=
  halves 201 512 (c0_201_1024 inv) (c0_713_1024 inv)

private theorem c0_201_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 201 256 :=
  halves 201 256 (c0_201_512 inv) (c0_457_512 inv)

private theorem c0_73_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 73 128 :=
  halves 73 128 (c0_73_256 inv) (c0_201_256 inv)

private theorem c0_9_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9 64 :=
  halves 9 64 (c0_9_128 inv) (c0_73_128 inv)

private theorem c0_105_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 105 128 :=
  halves 105 128 (c0_105_256 inv) (c0_233_256 inv)

private theorem c0_41_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 41 64 :=
  halves 41 64 (c0_41_128 inv) (c0_105_128 inv)

private theorem c0_9_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9 32 :=
  halves 9 32 (c0_9_64 inv) (c0_41_64 inv)

private theorem c0_9_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9 16 :=
  halves 9 16 (c0_9_32 inv) (c0_25_32 inv)

private theorem c0_1_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1 8 :=
  halves 1 8 (c0_1_16 inv) (c0_9_16 inv)

private theorem c0_5_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5 16 :=
  halves 5 16 (c0_5_32 inv) (c0_21_32 inv)

private theorem c0_205_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 205 512 :=
  halves 205 512 (c0_205_1024 inv) (c0_717_1024 inv)

private theorem c0_461_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 461 512 :=
  halves 461 512 (c0_461_1024 inv) (c0_973_1024 inv)

private theorem c0_205_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 205 256 :=
  halves 205 256 (c0_205_512 inv) (c0_461_512 inv)

private theorem c0_77_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 77 128 :=
  halves 77 128 (c0_77_256 inv) (c0_205_256 inv)

private theorem c0_13_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 13 64 :=
  halves 13 64 (c0_13_128 inv) (c0_77_128 inv)

private theorem c0_45_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 45 64 :=
  halves 45 64 (c0_45_128 inv) (c0_109_128 inv)

private theorem c0_13_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 13 32 :=
  halves 13 32 (c0_13_64 inv) (c0_45_64 inv)

private theorem c0_13_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 13 16 :=
  halves 13 16 (c0_13_32 inv) (c0_29_32 inv)

private theorem c0_5_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5 8 :=
  halves 5 8 (c0_5_16 inv) (c0_13_16 inv)

private theorem c0_1_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1 4 :=
  halves 1 4 (c0_1_8 inv) (c0_5_8 inv)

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

private def branch1 : Line := (740379334540710034,986049380773527552)

private theorem p1_0 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 branch1 (112699189681704227,150094635296999121) :=
  ordinary inv branch1 branch1 (112699189681704227,150094635296999121) 36 (by decide +kernel)

private theorem p1_1 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch1 (upper branch1) (112699189681704227,150094635296999121) :=
  ordinary inv branch1 (upper branch1) (112699189681704227,150094635296999121) 36 (by decide +kernel)

private theorem c1_0_1 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch1 branch1 (upper branch1)) 0 1 :=
  closeLeaf inv (p1_0 inv) (p1_1 inv) 0 1 0 (112699189681704227,150094635296999121)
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
end CollatzConjecture.Row314B02H11Incidence3
