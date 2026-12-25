import Collatz.Community.Ledger.Row314B02OddPaths
import Collatz.Community.Ledger.Row314Common34F11
import Collatz.Community.Ledger.Row314Common34F13
import Collatz.Community.Ledger.Row314Common34F18
import Collatz.Community.Ledger.Row314Exact30ComplementWallet001
import Collatz.Community.Ledger.Row314Exact30ComplementWallet006
import Collatz.Community.Ledger.Row314Exact30ComplementWallet030
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor021

namespace CollatzConjecture.Row314B02H11Incidence7
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def buyer : Line := (474372492973494418,493024690386763776)

private def branch0 : Line := (474372492973494418,493024690386763776)

private theorem p0_0 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (1299746056221585215,1350851717672992089) :=
  ordinary inv branch0 branch0 (1299746056221585215,1350851717672992089) 35 (by decide +kernel)

private theorem p0_1 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (433248685407195074,450283905890997363) :=
  ordinary inv branch0 (upper branch0) (433248685407195074,450283905890997363) 35 (by decide +kernel)

private theorem p0_2 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (11697714505994266937,12157665459056928801) :=
  chain (p0_0 inv) (purchased inv branch0 (40171262770,231928233984) (1735244601640583,1803473947459584) (1299746056221585215,1350851717672992089) (11697714505994266937,12157665459056928801) 71 CollatzConjecture.Row314Shared54Coupons.wallet379 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_3 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (35093143517982800804,36472996377170786403) :=
  chain (p0_0 inv) (purchased inv branch0 (33142546738,38654705664) (8226344778147949,8549802417586176) (1299746056221585215,1350851717672992089) (35093143517982800804,36472996377170786403) 77 CollatzConjecture.Row314Shared54Coupons.wallet18 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_4 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (105279430553948402351,109418989131512359209) :=
  chain (p0_0 inv) (purchased inv branch0 (1460530,603979776) (1172612668788240,1218719480020992) (1299746056221585215,1350851717672992089) (105279430553948402351,109418989131512359209) 46 CollatzConjecture.Row314Shared54Coupons.wallet5 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_5 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (2842544624956606861469,2954312706550833698643) :=
  chain (p0_0 inv) (purchased inv branch0 (152455474,603979776) (148074206006663097,153896443516551168) (1299746056221585215,1350851717672992089) (2842544624956606861469,2954312706550833698643) 72 CollatzConjecture.Row314Shared54Coupons.wallet93 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_6 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (35093143517982800827,36472996377170786403) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (439051751218,173946175488) (14281848573171,14843406974976) (35093143517982800827,36472996377170786403) (433248685407195074,450283905890997363) 70 CollatzConjecture.Row314Exact30ComplementWallets.ray160 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_7 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (433248685407195071,450283905890997363) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (269733682,301989888) (2313659468854110,2404631929946112) (433248685407195071,450283905890997363) (433248685407195074,450283905890997363) 65 CollatzConjecture.Row314Shared54Coupons.wallet24 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_8 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (105279430553948402410,109418989131512359209) :=
  chain (p0_3 inv) (flip (purchased inv branch0 (104076250930,231928233984) (1156829734427055,1202315964973056) (105279430553948402410,109418989131512359209) (35093143517982800804,36472996377170786403) 72 CollatzConjecture.Row314Shared54Coupons.wallet337 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_9 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (11697714505994266910,12157665459056928801) :=
  chain (p0_7 inv) (flip (purchased inv branch0 (269733682,301989888) (562219250931548946,584325558976905216) (11697714505994266910,12157665459056928801) (433248685407195071,450283905890997363) 65 CollatzConjecture.Row314Shared54Coupons.wallet24 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_10 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (35093143517982800824,36472996377170786403) :=
  chain (p0_6 inv) (flip (purchased inv branch0 (43265106226,82556485632) (14281848573173,14843406974976) (35093143517982800824,36472996377170786403) (35093143517982800827,36472996377170786403) 61 CollatzConjecture.Row314Common34Coupons.wallet580 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_11 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (315838291661845207900,328256967394537077627) :=
  chain (p0_1 inv) (purchased inv branch0 (1460530,603979776) (87747677633578132,91197892454252544) (433248685407195074,450283905890997363) (315838291661845207900,328256967394537077627) 76 CollatzConjecture.Row314Shared54Coupons.wallet5 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_12 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (11697714505994266934,12157665459056928801) :=
  chain (p0_0 inv) (flip (purchased inv branch0 (47681708338,48922361856) (270826165535734,281474976710656) (11697714505994266934,12157665459056928801) (1299746056221585215,1350851717672992089) 74 CollatzConjecture.Row314Shared54Coupons.wallet222 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_13 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (16046247607673894,16677181699666569) :=
  chain (p0_12 inv) (flip (purchased inv branch0 (37674436402,38654705664) (270826165535734,281474976710656) (16046247607673894,16677181699666569) (11697714505994266934,12157665459056928801) 80 CollatzConjecture.Row314Shared54Coupons.wallet3 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_14 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (144416228469065024,150094635296999121) :=
  chain (p0_12 inv) (purchased inv branch0 (144906105394,73383542784) (270826165535733,281474976710656) (11697714505994266934,12157665459056928801) (144416228469065024,150094635296999121) 73 CollatzConjecture.Row314Exact30ComplementWallets.ray737 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_15 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (947514874985535609598,984770902183611232881) :=
  chain (p0_1 inv) (purchased inv branch0 (3999368242,4831838208) (1624956993214409,1688849860263936) (433248685407195074,450283905890997363) (947514874985535609598,984770902183611232881) 78 CollatzConjecture.Row314Shared54Coupons.wallet10 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_16 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (48138742823021675,50031545098999707) :=
  chain (p0_15 inv) (flip (purchased inv branch0 (47992418866,57982058496) (1624956993214409,1688849860263936) (48138742823021675,50031545098999707) (947514874985535609598,984770902183611232881) 80 CollatzConjecture.Row314Shared54Coupons.wallet513 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_17 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (3899238168664756244,4052555153018976267) :=
  chain (p0_13 inv) (flip (purchased inv branch0 (13894730290,38654705664) (1828076617366211,1899956092796928) (3899238168664756244,4052555153018976267) (16046247607673894,16677181699666569) 78 CollatzConjecture.Row314Shared54Coupons.wallet40 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_18 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (433248685407195137,450283905890997363) :=
  chain (p0_13 inv) (flip (purchased inv branch0 (2340899412274,4947802324992) (76169859056925,79164837199872) (433248685407195137,450283905890997363) (16046247607673894,16677181699666569) 82 CollatzConjecture.Row314Shared54Coupons.wallet48 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_19 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (2842544624956606880999,2954312706550833698643) :=
  chain (p0_13 inv) (purchased inv branch0 (372019762,1207959552) (87747677633578132,91197892454252544) (16046247607673894,16677181699666569) (2842544624956606880999,2954312706550833698643) 77 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_20 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (144416228469065030,150094635296999121) :=
  chain (p0_13 inv) (purchased inv branch0 (33142546738,38654705664) (304679436227701,316659348799488) (16046247607673894,16677181699666569) (144416228469065030,150094635296999121) 77 CollatzConjecture.Row314Shared54Coupons.wallet18 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_21 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (1299746056221585272,1350851717672992089) :=
  chain (p0_13 inv) (purchased inv branch0 (22383350578,38654705664) (914038308683105,949978046398464) (16046247607673894,16677181699666569) (1299746056221585272,1350851717672992089) 77 CollatzConjecture.Row314Shared54Coupons.wallet186 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_22 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (11697714505994266981,12157665459056928801) :=
  chain (p0_13 inv) (purchased inv branch0 (454445362,603979776) (61004693026426,63403380965376) (16046247607673894,16677181699666569) (11697714505994266981,12157665459056928801) 56 CollatzConjecture.Row314Shared54Coupons.wallet0 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_23 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (315838291661845207480,328256967394537077627) :=
  chain (p0_14 inv) (purchased inv branch0 (1627863346,2415919104) (2084644744512426,2166612408926208) (144416228469065024,150094635296999121) (315838291661845207480,328256967394537077627) 52 CollatzConjecture.Row314Shared54Coupons.wallet12 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_24 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (105279430553948402390,109418989131512359209) :=
  chain (p0_14 inv) (purchased inv branch0 (18347083570,38654705664) (10968459704197266,11399736556781568) (144416228469065024,150094635296999121) (105279430553948402390,109418989131512359209) 79 CollatzConjecture.Row314Shared54Coupons.wallet38 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_25 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (3899238168664755794,4052555153018976267) :=
  chain (p0_20 inv) (purchased inv branch0 (372019762,1207959552) (31234402829530498,32462531054272512) (144416228469065030,150094635296999121) (3899238168664755794,4052555153018976267) 66 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_26 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (11697714505994267357,12157665459056928801) :=
  chain (p0_20 inv) (purchased inv branch0 (372019762,1207959552) (16452689556295900,17099604835172352) (144416228469065030,150094635296999121) (11697714505994267357,12157665459056928801) 73 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_27 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (3899238168664755812,4052555153018976267) :=
  chain (p0_21 inv) (purchased inv branch0 (412706098,603979776) (65810758225183601,68398419340689408) (1299746056221585272,1350851717672992089) (3899238168664755812,4052555153018976267) 74 CollatzConjecture.Row314Shared54Coupons.wallet73 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_28 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (11697714505994266984,12157665459056928801) :=
  chain (p0_22 inv) (purchased inv branch0 (98160194098,130459631616) (61004693026426,63403380965376) (11697714505994266981,12157665459056928801) (11697714505994266984,12157665459056928801) 59 CollatzConjecture.Row314Shared54Coupons.wallet219 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_29 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (947514874985535628216,984770902183611232881) :=
  chain (p0_16 inv) (flip (purchased inv branch0 (269733682,301989888) (394864549351101595,410390516044136448) (947514874985535628216,984770902183611232881) (48138742823021675,50031545098999707) 74 CollatzConjecture.Row314Shared54Coupons.wallet24 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_30 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3899238168664755620,4052555153018976267) :=
  chain (p0_16 inv) (flip (purchased inv branch0 (269733682,301989888) (4941380135140566,5135673858195456) (3899238168664755620,4052555153018976267) (48138742823021675,50031545098999707) 55 CollatzConjecture.Row314Shared54Coupons.wallet24 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_31 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (315838291661845210322,328256967394537077627) :=
  chain (p0_13 inv) (purchased inv branch0 (674009650,1207959552) (29249225877859377,30399297484750848) (16046247607673894,16677181699666569) (315838291661845210322,328256967394537077627) 77 CollatzConjecture.Row314Shared54Coupons.wallet13 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_32 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (3899238168664755683,4052555153018976267) :=
  chain (p0_31 inv) (purchased inv branch0 (1627863346,2415919104) (87747677633578132,91197892454252544) (315838291661845210322,328256967394537077627) (3899238168664755683,4052555153018976267) 78 CollatzConjecture.Row314Shared54Coupons.wallet12 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_33 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (1782916400852657,1853020188851841) :=
  chain (p0_10 inv) (flip (purchased inv branch0 (81030578482,154618822656) (14281848573173,14843406974976) (1782916400852657,1853020188851841) (35093143517982800824,36472996377170786403) 73 CollatzConjecture.Row314Shared54Coupons.wallet19 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_34 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (48138742823021722,50031545098999707) :=
  chain (p0_33 inv) (purchased inv branch0 (903873466162,927712935936) (793436031842,824633720832) (1782916400852657,1853020188851841) (48138742823021722,50031545098999707) 73 CollatzConjecture.Row314Shared54Coupons.wallet364 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_35 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (144416228469065153,150094635296999121) :=
  chain (p0_33 inv) (purchased inv branch0 (70029874,1207959552) (152339718113851,158329674399744) (1782916400852657,1853020188851841) (144416228469065153,150094635296999121) 71 CollatzConjecture.Row314Shared54Coupons.wallet49 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_36 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (1299746056221585917,1350851717672992089) :=
  chain (p0_33 inv) (flip (purchased inv branch0 (797778226,3057647616) (7312306469464848,7599824371187712) (1299746056221585917,1350851717672992089) (1782916400852657,1853020188851841) 70 CollatzConjecture.Row314Shared54Coupons.wallet119 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_37 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (144416228469065081,150094635296999121) :=
  chain (p0_33 inv) (flip (purchased inv branch0 (372019762,1207959552) (1083304662142940,1125899906842624) (144416228469065081,150094635296999121) (1782916400852657,1853020188851841) 77 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_38 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (5348749202557966,5559060566555523) :=
  chain (p0_33 inv) (purchased inv branch0 (161613874,301989888) (135413082767867,140737488355328) (1782916400852657,1853020188851841) (5348749202557966,5559060566555523) 72 CollatzConjecture.Row314Shared54Coupons.wallet28 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_39 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (1299746056221585461,1350851717672992089) :=
  chain (p0_33 inv) (purchased inv branch0 (372019762,1207959552) (3249913986428820,3377699720527872) (1782916400852657,1853020188851841) (1299746056221585461,1350851717672992089) 77 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_40 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (144416228469065065,150094635296999121) :=
  chain (p0_33 inv) (purchased inv branch0 (27844853554,38654705664) (8463317672991,8796093022208) (1782916400852657,1853020188851841) (144416228469065065,150094635296999121) 75 CollatzConjecture.Row314Shared54Coupons.wallet178 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_41 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (35093143517982800528,36472996377170786403) :=
  chain (p0_30 inv) (purchased inv branch0 (486070456114,463856467968) (28563697146346,29686813949952) (3899238168664755620,4052555153018976267) (35093143517982800528,36472996377170786403) 74 CollatzConjecture.Row314Exact30ComplementWallets.ray40 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_42 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3899238168664755674,4052555153018976267) :=
  chain (p0_16 inv) (purchased inv branch0 (654015538,2415919104) (5484229852098633,5699868278390784) (48138742823021675,50031545098999707) (3899238168664755674,4052555153018976267) 74 CollatzConjecture.Row314Shared54Coupons.wallet242 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_43 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (11697714505994267006,12157665459056928801) :=
  chain (p0_42 inv) (purchased inv branch0 (6246272818,14495514624) (6169758583610962,6412351813189632) (3899238168664755674,4052555153018976267) (11697714505994267006,12157665459056928801) 72 CollatzConjecture.Row314Shared54Coupons.wallet37 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_44 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (947514874985535626999,984770902183611232881) :=
  chain (p0_42 inv) (purchased inv branch0 (8798305330,19327352832) (1156829734427055,1202315964973056) (3899238168664755674,4052555153018976267) (947514874985535626999,984770902183611232881) 70 CollatzConjecture.Row314Common34Coupons.wallet359 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_45 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (11697714505994265839,12157665459056928801) :=
  chain (p0_16 inv) (purchased inv branch0 (16391605042,38654705664) (406239248303602,422212465065984) (48138742823021675,50031545098999707) (11697714505994265839,12157665459056928801) 79 CollatzConjecture.Row314Shared54Coupons.wallet23 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_46 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (433248685407195032,450283905890997363) :=
  chain (p0_45 inv) (purchased inv branch0 (36881111602,86973087744) (406239248303602,422212465065984) (11697714505994265839,12157665459056928801) (433248685407195032,450283905890997363) 77 CollatzConjecture.Row314Common34Coupons.wallet447 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem c0_0_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 0 8 :=
  closeLeaf inv (p0_0 inv) (p0_10 inv) 0 8 3 (4386642939747850103,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_4_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4 16 :=
  closeLeaf inv (p0_0 inv) (p0_7 inv) 4 16 4 (3770523521388873884,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_12_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 12 32 :=
  closeLeaf inv (p0_13 inv) (p0_40 inv) 12 32 5 (182395486128098861,450283905890997363)
    (by decide +kernel) (by decide +kernel)

private theorem c0_28_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 28 128 :=
  closeLeaf inv (p0_13 inv) (p0_37 inv) 28 128 7 (101884359768399386,450283905890997363)
    (by decide +kernel) (by decide +kernel)

private theorem c0_92_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 92 512 :=
  closeLeaf inv (p0_22 inv) (p0_7 inv) 92 512 9 (59600545492107922559,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_348_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 348 8192 :=
  closeLeaf inv (p0_28 inv) (p0_29 inv) 348 8192 13 (125847578919024259523,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_4444_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4444 8192 :=
  closeLeaf inv (p0_18 inv) (p0_37 inv) 4444 8192 13 (6596724000800169173,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2396_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2396 16384 :=
  closeLeaf inv (p0_26 inv) (p0_1 inv) 2396 16384 14 (432212877778366342097,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_10588_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 10588 16384 :=
  closeLeaf inv (p0_32 inv) (p0_43 inv) 10588 16384 14 (1909369231053783191414,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_6492_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6492 16384 :=
  closeLeaf inv (p0_18 inv) (p0_37 inv) 6492 16384 14 (14454210548346602060,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_14684_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 14684 16384 :=
  closeLeaf inv (p0_23 inv) (p0_6 inv) 14684 16384 14 (71494580007670273633973,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1372_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1372 8192 :=
  closeLeaf inv (p0_21 inv) (p0_1 inv) 1372 8192 13 (18338395082884387847,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_5468_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5468 16384 :=
  closeLeaf inv (p0_13 inv) (p0_37 inv) 5468 16384 14 (4058216091591142637,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_13660_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 13660 16384 :=
  closeLeaf inv (p0_27 inv) (p0_16 inv) 13660 16384 14 (821100954510688169972,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3420_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3420 16384 :=
  closeLeaf inv (p0_21 inv) (p0_16 inv) 3420 16384 14 (68539713548643716474,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_11612_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 11612 32768 :=
  closeLeaf inv (p0_0 inv) (p0_30 inv) 11612 32768 15 (1047006887606605148789,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_27996_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 27996 32768 :=
  closeLeaf inv (p0_5 inv) (p0_9 inv) 27996 32768 15 (68152407503814593948972,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_7516_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7516 8192 :=
  closeLeaf inv (p0_27 inv) (p0_16 inv) 7516 8192 13 (301207910794555971761,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_860_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 860 1024 :=
  closeLeaf inv (p0_28 inv) (p0_7 inv) 860 1024 10 (275992998291956769500,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_220_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 220 512 :=
  closeLeaf inv (p0_28 inv) (p0_7 inv) 220 512 9 (47221595780247397322,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_476_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 476 1024 :=
  closeLeaf inv (p0_13 inv) (p0_38 inv) 476 1024 10 (209734753798361270,450283905890997363)
    (by decide +kernel) (by decide +kernel)

private theorem c0_988_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 988 2048 :=
  closeLeaf inv (p0_19 inv) (p0_44 inv) 988 2048 11 (346666967862995514246626,717897987691852588770249)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2012_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2012 2048 :=
  closeLeaf inv (p0_20 inv) (p0_39 inv) 2012 2048 11 (35849004811711721216,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_60_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 60 16384 :=
  closeLeaf inv (p0_18 inv) (p0_39 inv) 60 16384 14 (1221390157185917354,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_8252_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 8252 16384 :=
  closeLeaf inv (p0_2 inv) (p0_41 inv) 8252 16384 14 (496049621563363368491,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_4156_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4156 16384 :=
  closeLeaf inv (p0_4 inv) (p0_41 inv) 4156 16384 14 (749570688052381680812,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_12348_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 12348 16384 :=
  closeLeaf inv (p0_13 inv) (p0_35 inv) 12348 16384 14 (27490457300343191732,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2108_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2108 8192 :=
  closeLeaf inv (p0_23 inv) (p0_10 inv) 2108 8192 13 (20535206385610483298021,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_6204_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6204 32768 :=
  closeLeaf inv (p0_14 inv) (p0_39 inv) 6204 32768 15 (20719625488356220244,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_22588_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 22588 65536 :=
  closeLeaf inv (p0_17 inv) (p0_40 inv) 22588 65536 16 (113143680081168599774,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_55356_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 55356 131072 :=
  closeLeaf inv (p0_14 inv) (p0_36 inv) 55356 131072 17 (138636081889218569294,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_120892_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 120892 262144 :=
  closeLeaf inv (p0_0 inv) (p0_41 inv) 120892 262144 18 (36785894718758183634899,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_251964_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 251964 262144 :=
  closeLeaf inv (p0_25 inv) (p0_46 inv) 251964 262144 18 (8518790695243826507399,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_14396_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 14396 16384 :=
  closeLeaf inv (p0_13 inv) (p0_34 inv) 14396 16384 14 (10683193949163180011,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1084_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1084 65536 :=
  closeLeaf inv (p0_2 inv) (p0_10 inv) 1084 65536 16 (440183375041725815213,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_33852_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 33852 65536 :=
  closeLeaf inv (p0_2 inv) (p0_11 inv) 33852 65536 16 (41203771663561432377320,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_17468_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 17468 32768 :=
  closeLeaf inv (p0_20 inv) (p0_7 inv) 17468 32768 15 (58332403002313593722,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_9276_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9276 32768 :=
  closeLeaf inv (p0_2 inv) (p0_11 inv) 9276 32768 15 (7527570339822827452373,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_25660_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 25660 32768 :=
  closeLeaf inv (p0_22 inv) (p0_30 inv) 25660 32768 15 (2313553057700175455141,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_5180_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5180 8192 :=
  closeLeaf inv (p0_14 inv) (p0_7 inv) 5180 8192 13 (69201128311985836073,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3132_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3132 4096 :=
  closeLeaf inv (p0_23 inv) (p0_10 inv) 3132 4096 12 (20337341180146364687294,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_572_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 572 2048 :=
  closeLeaf inv (p0_23 inv) (p0_10 inv) 572 2048 11 (2479554803865283421618,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1596_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1596 4096 :=
  closeLeaf inv (p0_32 inv) (p0_1 inv) 1596 4096 12 (383945770205085220535,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3644_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3644 8192 :=
  closeLeaf inv (p0_13 inv) (p0_38 inv) 3644 8192 13 (1803150661104713657,4052555153018976267)
    (by decide +kernel) (by decide +kernel)

private theorem c0_7740_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7740 16384 :=
  closeLeaf inv (p0_32 inv) (p0_46 inv) 7740 16384 14 (155091843623375172488,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_15932_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 15932 16384 :=
  closeLeaf inv (p0_4 inv) (p0_9 inv) 15932 16384 14 (8618948837657380205135,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_316_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 316 512 :=
  closeLeaf inv (p0_13 inv) (p0_37 inv) 316 512 9 (2508802083052072769,4052555153018976267)
    (by decide +kernel) (by decide +kernel)

private theorem c0_188_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 188 256 :=
  closeLeaf inv (p0_14 inv) (p0_16 inv) 188 256 8 (26921939306351916584,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_124_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 124 512 :=
  closeLeaf inv (p0_14 inv) (p0_16 inv) 124 512 9 (26705535318088829975,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_380_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 380 4096 :=
  closeLeaf inv (p0_8 inv) (p0_9 inv) 380 4096 12 (274775725857976907312,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2428_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2428 4096 :=
  closeLeaf inv (p0_14 inv) (p0_1 inv) 2428 4096 12 (64886373301236805802,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1404_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1404 2048 :=
  closeLeaf inv (p0_24 inv) (p0_9 inv) 1404 2048 11 (2026707804991370663945,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_892_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 892 4096 :=
  closeLeaf inv (p0_0 inv) (p0_9 inv) 892 4096 12 (214688271392277039881,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2940_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2940 8192 :=
  closeLeaf inv (p0_2 inv) (p0_9 inv) 2940 8192 13 (353536861242041328161,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_7036_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7036 8192 :=
  closeLeaf inv (p0_3 inv) (p0_10 inv) 7036 8192 13 (7613300811004622501411,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1916_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1916 2048 :=
  closeLeaf inv (p0_8 inv) (p0_9 inv) 1916 2048 11 (921761993876359696202,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_252_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 252 256 :=
  closeLeaf inv (p0_13 inv) (p0_37 inv) 252 256 8 (1334821792616467157,1350851717672992089)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2 4 :=
  closeLeaf inv (p0_14 inv) (p0_1 inv) 2 4 2 (333454124297297450,450283905890997363)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1 4 :=
  closeLeaf inv (p0_0 inv) (p0_7 inv) 1 4 2 (662649443473644326,1350851717672992089)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3 4 :=
  closeLeaf inv (p0_19 inv) (p0_44 inv) 3 4 2 (2926370686152276994232,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_348_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 348 4096 :=
  halves 348 4096 (c0_348_8192 inv) (c0_4444_8192 inv)

private theorem c0_2396_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2396 8192 :=
  halves 2396 8192 (c0_2396_16384 inv) (c0_10588_16384 inv)

private theorem c0_6492_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6492 8192 :=
  halves 6492 8192 (c0_6492_16384 inv) (c0_14684_16384 inv)

private theorem c0_2396_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2396 4096 :=
  halves 2396 4096 (c0_2396_8192 inv) (c0_6492_8192 inv)

private theorem c0_348_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 348 2048 :=
  halves 348 2048 (c0_348_4096 inv) (c0_2396_4096 inv)

private theorem c0_5468_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5468 8192 :=
  halves 5468 8192 (c0_5468_16384 inv) (c0_13660_16384 inv)

private theorem c0_1372_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1372 4096 :=
  halves 1372 4096 (c0_1372_8192 inv) (c0_5468_8192 inv)

private theorem c0_11612_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 11612 16384 :=
  halves 11612 16384 (c0_11612_32768 inv) (c0_27996_32768 inv)

private theorem c0_3420_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3420 8192 :=
  halves 3420 8192 (c0_3420_16384 inv) (c0_11612_16384 inv)

private theorem c0_3420_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3420 4096 :=
  halves 3420 4096 (c0_3420_8192 inv) (c0_7516_8192 inv)

private theorem c0_1372_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1372 2048 :=
  halves 1372 2048 (c0_1372_4096 inv) (c0_3420_4096 inv)

private theorem c0_348_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 348 1024 :=
  halves 348 1024 (c0_348_2048 inv) (c0_1372_2048 inv)

private theorem c0_348_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 348 512 :=
  halves 348 512 (c0_348_1024 inv) (c0_860_1024 inv)

private theorem c0_92_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 92 256 :=
  halves 92 256 (c0_92_512 inv) (c0_348_512 inv)

private theorem c0_988_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 988 1024 :=
  halves 988 1024 (c0_988_2048 inv) (c0_2012_2048 inv)

private theorem c0_476_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 476 512 :=
  halves 476 512 (c0_476_1024 inv) (c0_988_1024 inv)

private theorem c0_220_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 220 256 :=
  halves 220 256 (c0_220_512 inv) (c0_476_512 inv)

private theorem c0_92_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 92 128 :=
  halves 92 128 (c0_92_256 inv) (c0_220_256 inv)

private theorem c0_28_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 28 64 :=
  halves 28 64 (c0_28_128 inv) (c0_92_128 inv)

private theorem c0_60_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 60 8192 :=
  halves 60 8192 (c0_60_16384 inv) (c0_8252_16384 inv)

private theorem c0_4156_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4156 8192 :=
  halves 4156 8192 (c0_4156_16384 inv) (c0_12348_16384 inv)

private theorem c0_60_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 60 4096 :=
  halves 60 4096 (c0_60_8192 inv) (c0_4156_8192 inv)

private theorem c0_120892_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 120892 131072 :=
  halves 120892 131072 (c0_120892_262144 inv) (c0_251964_262144 inv)

private theorem c0_55356_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 55356 65536 :=
  halves 55356 65536 (c0_55356_131072 inv) (c0_120892_131072 inv)

private theorem c0_22588_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 22588 32768 :=
  halves 22588 32768 (c0_22588_65536 inv) (c0_55356_65536 inv)

private theorem c0_6204_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6204 16384 :=
  halves 6204 16384 (c0_6204_32768 inv) (c0_22588_32768 inv)

private theorem c0_6204_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6204 8192 :=
  halves 6204 8192 (c0_6204_16384 inv) (c0_14396_16384 inv)

private theorem c0_2108_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2108 4096 :=
  halves 2108 4096 (c0_2108_8192 inv) (c0_6204_8192 inv)

private theorem c0_60_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 60 2048 :=
  halves 60 2048 (c0_60_4096 inv) (c0_2108_4096 inv)

private theorem c0_1084_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1084 32768 :=
  halves 1084 32768 (c0_1084_65536 inv) (c0_33852_65536 inv)

private theorem c0_1084_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1084 16384 :=
  halves 1084 16384 (c0_1084_32768 inv) (c0_17468_32768 inv)

private theorem c0_9276_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9276 16384 :=
  halves 9276 16384 (c0_9276_32768 inv) (c0_25660_32768 inv)

private theorem c0_1084_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1084 8192 :=
  halves 1084 8192 (c0_1084_16384 inv) (c0_9276_16384 inv)

private theorem c0_1084_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1084 4096 :=
  halves 1084 4096 (c0_1084_8192 inv) (c0_5180_8192 inv)

private theorem c0_1084_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1084 2048 :=
  halves 1084 2048 (c0_1084_4096 inv) (c0_3132_4096 inv)

private theorem c0_60_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 60 1024 :=
  halves 60 1024 (c0_60_2048 inv) (c0_1084_2048 inv)

private theorem c0_7740_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7740 8192 :=
  halves 7740 8192 (c0_7740_16384 inv) (c0_15932_16384 inv)

private theorem c0_3644_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3644 4096 :=
  halves 3644 4096 (c0_3644_8192 inv) (c0_7740_8192 inv)

private theorem c0_1596_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1596 2048 :=
  halves 1596 2048 (c0_1596_4096 inv) (c0_3644_4096 inv)

private theorem c0_572_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 572 1024 :=
  halves 572 1024 (c0_572_2048 inv) (c0_1596_2048 inv)

private theorem c0_60_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 60 512 :=
  halves 60 512 (c0_60_1024 inv) (c0_572_1024 inv)

private theorem c0_60_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 60 256 :=
  halves 60 256 (c0_60_512 inv) (c0_316_512 inv)

private theorem c0_60_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 60 128 :=
  halves 60 128 (c0_60_256 inv) (c0_188_256 inv)

private theorem c0_380_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 380 2048 :=
  halves 380 2048 (c0_380_4096 inv) (c0_2428_4096 inv)

private theorem c0_380_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 380 1024 :=
  halves 380 1024 (c0_380_2048 inv) (c0_1404_2048 inv)

private theorem c0_2940_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2940 4096 :=
  halves 2940 4096 (c0_2940_8192 inv) (c0_7036_8192 inv)

private theorem c0_892_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 892 2048 :=
  halves 892 2048 (c0_892_4096 inv) (c0_2940_4096 inv)

private theorem c0_892_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 892 1024 :=
  halves 892 1024 (c0_892_2048 inv) (c0_1916_2048 inv)

private theorem c0_380_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 380 512 :=
  halves 380 512 (c0_380_1024 inv) (c0_892_1024 inv)

private theorem c0_124_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 124 256 :=
  halves 124 256 (c0_124_512 inv) (c0_380_512 inv)

private theorem c0_124_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 124 128 :=
  halves 124 128 (c0_124_256 inv) (c0_252_256 inv)

private theorem c0_60_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 60 64 :=
  halves 60 64 (c0_60_128 inv) (c0_124_128 inv)

private theorem c0_28_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 28 32 :=
  halves 28 32 (c0_28_64 inv) (c0_60_64 inv)

private theorem c0_12_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 12 16 :=
  halves 12 16 (c0_12_32 inv) (c0_28_32 inv)

private theorem c0_4_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4 8 :=
  halves 4 8 (c0_4_16 inv) (c0_12_16 inv)

private theorem c0_0_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 0 4 :=
  halves 0 4 (c0_0_8 inv) (c0_4_8 inv)

private theorem c0_0_2 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 0 2 :=
  halves 0 2 (c0_0_4 inv) (c0_2_4 inv)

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
end CollatzConjecture.Row314B02H11Incidence7
