import Collatz.Community.Ledger.Row314B02OddPaths
import Collatz.Community.Ledger.Row314Common34F11
import Collatz.Community.Ledger.Row314Common34F13
import Collatz.Community.Ledger.Row314Common34F18
import Collatz.Community.Ledger.Row314Common34F26
import Collatz.Community.Ledger.Row314Common34F35
import Collatz.Community.Ledger.Row314Common34F41
import Collatz.Community.Ledger.Row314Exact30ComplementWallet001
import Collatz.Community.Ledger.Row314Exact30ComplementWallet006
import Collatz.Community.Ledger.Row314Exact30ComplementWallet017
import Collatz.Community.Ledger.Row314Exact30ComplementWallet091
import Collatz.Community.Ledger.Row314Exact30ComplementWallet114
import Collatz.Community.Ledger.Row314Exact62Wallet10
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor011
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor014
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor017
import Collatz.Community.Ledger.Row314Shared54Floor018
import Collatz.Community.Ledger.Row314Shared54Floor019
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor022
import Collatz.Community.Ledger.Row314Shared54Floor026

namespace CollatzConjecture.Row314B02H11Incidence2
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def buyer : Line := (145689366048985234,493024690386763776)

private def branch0 : Line := (145689366048985234,493024690386763776)

private theorem p0_0 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (399178244439590489,1350851717672992089) :=
  ordinary inv branch0 branch0 (399178244439590489,1350851717672992089) 35 (by decide +kernel)

private theorem p0_1 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (133059414813196832,450283905890997363) :=
  ordinary inv branch0 (upper branch0) (133059414813196832,450283905890997363) 35 (by decide +kernel)

private theorem p0_2 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (3592604199956314403,12157665459056928801) :=
  chain (p0_0 inv) (purchased inv branch0 (40171262770,231928233984) (532928636667527,1803473947459584) (399178244439590489,1350851717672992089) (3592604199956314403,12157665459056928801) 71 CollatzConjecture.Row314Shared54Coupons.wallet379 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_3 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (10777812599868943202,36472996377170786403) :=
  chain (p0_0 inv) (purchased inv branch0 (33142546738,38654705664) (2526476499757165,8549802417586176) (399178244439590489,1350851717672992089) (10777812599868943202,36472996377170786403) 77 CollatzConjecture.Row314Shared54Coupons.wallet18 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_4 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (873002820589384397453,2954312706550833698643) :=
  chain (p0_0 inv) (flip (purchased inv branch0 (11934093106,38654705664) (421079416626194,1424967069597696) (873002820589384397453,2954312706550833698643) (399178244439590489,1350851717672992089) 76 CollatzConjecture.Row314Shared54Coupons.wallet158 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_5 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (32333437799606829545,109418989131512359209) :=
  chain (p0_0 inv) (purchased inv branch0 (1460530,603979776) (360133015440912,1218719480020992) (399178244439590489,1350851717672992089) (32333437799606829545,109418989131512359209) 46 CollatzConjecture.Row314Shared54Coupons.wallet5 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_6 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (873002820589384395707,2954312706550833698643) :=
  chain (p0_0 inv) (purchased inv branch0 (152455474,603979776) (45476576995628985,153896443516551168) (399178244439590489,1350851717672992089) (873002820589384395707,2954312706550833698643) 72 CollatzConjecture.Row314Shared54Coupons.wallet93 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_7 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (97000313398820488118,328256967394537077627) :=
  chain (p0_0 inv) (purchased inv branch0 (2949771826,4831838208) (1011731708673508,3423782572130304) (399178244439590489,1350851717672992089) (97000313398820488118,328256967394537077627) 60 CollatzConjecture.Row314Shared54Coupons.wallet54 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_8 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (291000940196461470472,984770902183611232881) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (401573170,1207959552) (12790287280020652,43283374739030016) (291000940196461470472,984770902183611232881) (133059414813196832,450283905890997363) 68 CollatzConjecture.Row314Shared54Coupons.wallet111 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_9 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (10777812599868943225,36472996377170786403) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (439051751218,173946175488) (4386243923187,14843406974976) (10777812599868943225,36472996377170786403) (133059414813196832,450283905890997363) 70 CollatzConjecture.Row314Exact30ComplementWallets.ray160 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_10 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (10777812599868943144,36472996377170786403) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (184238198578,1236950581248) (118428585926117,400771988324352) (10777812599868943144,36472996377170786403) (133059414813196832,450283905890997363) 76 CollatzConjecture.Row314Exact30ComplementWallets.ray2184 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_11 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (133059414813196829,450283905890997363) :=
  chain (p0_1 inv) (flip (purchased inv branch0 (269733682,301989888) (710571515556702,2404631929946112) (133059414813196829,450283905890997363) (133059414813196832,450283905890997363) 65 CollatzConjecture.Row314Shared54Coupons.wallet24 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_12 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (97000313398820489576,328256967394537077627) :=
  chain (p0_1 inv) (purchased inv branch0 (1627863346,2415919104) (17053716373360869,57711166318706688) (133059414813196832,450283905890997363) (97000313398820489576,328256967394537077627) 71 CollatzConjecture.Row314Shared54Coupons.wallet12 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_13 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (32333437799606829604,109418989131512359209) :=
  chain (p0_3 inv) (flip (purchased inv branch0 (104076250930,231928233984) (355285757778351,1202315964973056) (32333437799606829604,109418989131512359209) (10777812599868943202,36472996377170786403) 72 CollatzConjecture.Row314Shared54Coupons.wallet337 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_14 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3592604199956314376,12157665459056928801) :=
  chain (p0_11 inv) (flip (purchased inv branch0 (269733682,301989888) (172668878280278802,584325558976905216) (3592604199956314376,12157665459056928801) (133059414813196829,450283905890997363) 65 CollatzConjecture.Row314Shared54Coupons.wallet24 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_15 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (10777812599868943222,36472996377170786403) :=
  chain (p0_9 inv) (flip (purchased inv branch0 (43265106226,82556485632) (4386243923189,14843406974976) (10777812599868943222,36472996377170786403) (10777812599868943225,36472996377170786403) 61 CollatzConjecture.Row314Common34Coupons.wallet580 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_16 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (4928126474562848,16677181699666569) :=
  chain (p0_0 inv) (flip (purchased inv branch0 (372019762,1207959552) (83176181061964,281474976710656) (4928126474562848,16677181699666569) (399178244439590489,1350851717672992089) 75 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_17 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (873002820589384395403,2954312706550833698643) :=
  chain (p0_0 inv) (purchased inv branch0 (372019762,1207959552) (2245756888673036,7599824371187712) (399178244439590489,1350851717672992089) (873002820589384395403,2954312706550833698643) 75 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_18 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (32333437799606829226,109418989131512359209) :=
  chain (p0_0 inv) (purchased inv branch0 (454445362,603979776) (121270871988343959,410390516044136448) (399178244439590489,1350851717672992089) (32333437799606829226,109418989131512359209) 75 CollatzConjecture.Row314Shared54Coupons.wallet0 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_19 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (97000313398820489482,328256967394537077627) :=
  chain (p0_1 inv) (purchased inv branch0 (1460530,603979776) (26949082664076436,91197892454252544) (133059414813196832,450283905890997363) (97000313398820489482,328256967394537077627) 76 CollatzConjecture.Row314Shared54Coupons.wallet5 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_20 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (97000313398820489479,328256967394537077627) :=
  chain (p0_1 inv) (purchased inv branch0 (1460530,603979776) (40423623996114654,136796838681378816) (133059414813196832,450283905890997363) (97000313398820489479,328256967394537077627) 75 CollatzConjecture.Row314Shared54Coupons.wallet5 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_21 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (1197534733318772066,4052555153018976267) :=
  chain (p0_16 inv) (flip (purchased inv branch0 (13894730290,38654705664) (561439222168259,1899956092796928) (1197534733318772066,4052555153018976267) (4928126474562848,16677181699666569) 78 CollatzConjecture.Row314Shared54Coupons.wallet40 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_22 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (133059414813196895,450283905890997363) :=
  chain (p0_16 inv) (flip (purchased inv branch0 (2340899412274,4947802324992) (23393300923677,79164837199872) (133059414813196895,450283905890997363) (4928126474562848,16677181699666569) 82 CollatzConjecture.Row314Shared54Coupons.wallet48 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_23 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (10777812599868947218,36472996377170786403) :=
  chain (p0_16 inv) (purchased inv branch0 (7982714674,231928233984) (499057086371786,1688849860263936) (4928126474562848,16677181699666569) (10777812599868947218,36472996377170786403) 82 CollatzConjecture.Row314Shared54Coupons.wallet277 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_24 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (3592604199956315230,12157665459056928801) :=
  chain (p0_16 inv) (flip (purchased inv branch0 (5640606514,7247757312) (2994342518230715,10133099161583616) (3592604199956315230,12157665459056928801) (4928126474562848,16677181699666569) 78 CollatzConjecture.Row314Shared54Coupons.wallet524 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_25 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (399178244439590516,1350851717672992089) :=
  chain (p0_16 inv) (purchased inv branch0 (152455474,603979776) (332704724247857,1125899906842624) (4928126474562848,16677181699666569) (399178244439590516,1350851717672992089) 76 CollatzConjecture.Row314Shared54Coupons.wallet93 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_26 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (873002820589384415237,2954312706550833698643) :=
  chain (p0_16 inv) (purchased inv branch0 (372019762,1207959552) (26949082664076436,91197892454252544) (4928126474562848,16677181699666569) (873002820589384415237,2954312706550833698643) 77 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_27 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (44353138271065616,150094635296999121) :=
  chain (p0_16 inv) (purchased inv branch0 (33142546738,38654705664) (93573203694709,316659348799488) (4928126474562848,16677181699666569) (44353138271065616,150094635296999121) 77 CollatzConjecture.Row314Shared54Coupons.wallet18 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_28 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (399178244439590546,1350851717672992089) :=
  chain (p0_16 inv) (purchased inv branch0 (22383350578,38654705664) (280719611084129,949978046398464) (4928126474562848,16677181699666569) (399178244439590546,1350851717672992089) 77 CollatzConjecture.Row314Shared54Coupons.wallet186 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_29 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (97000313398820502410,328256967394537077627) :=
  chain (p0_16 inv) (purchased inv branch0 (18347083570,38654705664) (1684317666504777,5699868278390784) (4928126474562848,16677181699666569) (97000313398820502410,328256967394537077627) 78 CollatzConjecture.Row314Shared54Coupons.wallet38 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_30 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (32333437799606831984,109418989131512359209) :=
  chain (p0_16 inv) (purchased inv branch0 (28010759986,38654705664) (3368635333009554,11399736556781568) (4928126474562848,16677181699666569) (32333437799606831984,109418989131512359209) 79 CollatzConjecture.Row314Shared54Coupons.wallet151 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_31 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (873002820589384432594,2954312706550833698643) :=
  chain (p0_16 inv) (purchased inv branch0 (61941834802,154618822656) (374292814778839,1266637395197952) (4928126474562848,16677181699666569) (873002820589384432594,2954312706550833698643) 81 CollatzConjecture.Row314Shared54Coupons.wallet431 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_32 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (3592604199956314447,12157665459056928801) :=
  chain (p0_16 inv) (purchased inv branch0 (454445362,603979776) (18735772382842,63403380965376) (4928126474562848,16677181699666569) (3592604199956314447,12157665459056928801) 56 CollatzConjecture.Row314Shared54Coupons.wallet0 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_33 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (7857025385304459656170,26588814358957503287787) :=
  chain (p0_16 inv) (flip (purchased inv branch0 (11934093106,38654705664) (83176181061964,281474976710656) (7857025385304459656170,26588814358957503287787) (4928126474562848,16677181699666569) 80 CollatzConjecture.Row314Shared54Coupons.wallet158 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_34 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (97000313398820488448,328256967394537077627) :=
  chain (p0_16 inv) (purchased inv branch0 (107067702322,154618822656) (187146407389419,633318697598976) (4928126474562848,16677181699666569) (97000313398820488448,328256967394537077627) 80 CollatzConjecture.Row314Shared54Coupons.wallet536 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_35 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (291000940196461454344,984770902183611232881) :=
  chain (p0_1 inv) (purchased inv branch0 (3999368242,4831838208) (499057086371785,1688849860263936) (133059414813196832,450283905890997363) (291000940196461454344,984770902183611232881) 78 CollatzConjecture.Row314Shared54Coupons.wallet10 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_36 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (14784379423688537,50031545098999707) :=
  chain (p0_35 inv) (flip (purchased inv branch0 (47992418866,57982058496) (499057086371785,1688849860263936) (14784379423688537,50031545098999707) (291000940196461454344,984770902183611232881) 80 CollatzConjecture.Row314Shared54Coupons.wallet513 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_37 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (2619008461768152669689,8862938119652501095929) :=
  chain (p0_1 inv) (purchased inv branch0 (3999368242,4831838208) (93573203694709,316659348799488) (133059414813196832,450283905890997363) (2619008461768152669689,8862938119652501095929) 74 CollatzConjecture.Row314Shared54Coupons.wallet10 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_38 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3592604199956313680,12157665459056928801) :=
  chain (p0_37 inv) (flip (purchased inv branch0 (47992418866,57982058496) (93573203694709,316659348799488) (3592604199956313680,12157665459056928801) (2619008461768152669689,8862938119652501095929) 76 CollatzConjecture.Row314Shared54Coupons.wallet513 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_39 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (399178244439590543,1350851717672992089) :=
  chain (p0_27 inv) (purchased inv branch0 (1414434610,14495514624) (1263238249878583,4274901208793088) (44353138271065616,150094635296999121) (399178244439590543,1350851717672992089) 73 CollatzConjecture.Row314Shared54Coupons.wallet22 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_40 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (1197534733318771616,4052555153018976267) :=
  chain (p0_27 inv) (purchased inv branch0 (372019762,1207959552) (9592715460015490,32462531054272512) (44353138271065616,150094635296999121) (1197534733318771616,4052555153018976267) 66 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_41 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (32333437799606833352,109418989131512359209) :=
  chain (p0_27 inv) (purchased inv branch0 (363824434,603979776) (10105905999028664,34199209670344704) (44353138271065616,150094635296999121) (32333437799606833352,109418989131512359209) 73 CollatzConjecture.Row314Shared54Coupons.wallet36 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_42 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (3592604199956314823,12157665459056928801) :=
  chain (p0_27 inv) (purchased inv branch0 (372019762,1207959552) (5052952999514332,17099604835172352) (44353138271065616,150094635296999121) (3592604199956314823,12157665459056928801) 73 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_43 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (32333437799606833058,109418989131512359209) :=
  chain (p0_27 inv) (purchased inv branch0 (269733682,301989888) (136429730986886970,461689330549653504) (44353138271065616,150094635296999121) (32333437799606833058,109418989131512359209) 71 CollatzConjecture.Row314Shared54Coupons.wallet24 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_44 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (3592604199956316118,12157665459056928801) :=
  chain (p0_22 inv) (flip (purchased inv branch0 (2521372978,9663676416) (1497171259115358,5066549580791808) (3592604199956316118,12157665459056928801) (133059414813196895,450283905890997363) 79 CollatzConjecture.Row314Shared54Coupons.wallet152 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_45 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (10777812599868943862,36472996377170786403) :=
  chain (p0_25 inv) (purchased inv branch0 (363824434,603979776) (121270871988343968,410390516044136448) (399178244439590516,1350851717672992089) (10777812599868943862,36472996377170786403) 75 CollatzConjecture.Row314Shared54Coupons.wallet36 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_46 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (1197534733318771634,4052555153018976267) :=
  chain (p0_28 inv) (purchased inv branch0 (412706098,603979776) (20211811998057329,68398419340689408) (399178244439590546,1350851717672992089) (1197534733318771634,4052555153018976267) 74 CollatzConjecture.Row314Shared54Coupons.wallet73 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_47 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (32333437799606833982,109418989131512359209) :=
  chain (p0_28 inv) (flip (purchased inv branch0 (729231922,2415919104) (1199089432501936,4057816381784064) (32333437799606833982,109418989131512359209) (399178244439590546,1350851717672992089) 64 CollatzConjecture.Row314Shared54Coupons.wallet109 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_48 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (3592604199956314450,12157665459056928801) :=
  chain (p0_32 inv) (purchased inv branch0 (98160194098,130459631616) (18735772382842,63403380965376) (3592604199956314447,12157665459056928801) (3592604199956314450,12157665459056928801) 59 CollatzConjecture.Row314Shared54Coupons.wallet219 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_49 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (97000313398820491904,328256967394537077627) :=
  chain (p0_16 inv) (purchased inv branch0 (674009650,1207959552) (8983027554692145,30399297484750848) (4928126474562848,16677181699666569) (97000313398820491904,328256967394537077627) 77 CollatzConjecture.Row314Shared54Coupons.wallet13 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_50 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (1197534733318771505,4052555153018976267) :=
  chain (p0_49 inv) (purchased inv branch0 (1627863346,2415919104) (26949082664076436,91197892454252544) (97000313398820491904,328256967394537077627) (1197534733318771505,4052555153018976267) 78 CollatzConjecture.Row314Shared54Coupons.wallet12 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_51 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (291000940196461468850,984770902183611232881) :=
  chain (p0_16 inv) (purchased inv branch0 (152455474,603979776) (1684317666504777,5699868278390784) (4928126474562848,16677181699666569) (291000940196461468850,984770902183611232881) 72 CollatzConjecture.Row314Shared54Coupons.wallet93 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_52 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (133059414813196831,450283905890997363) :=
  chain (p0_51 inv) (flip (purchased inv branch0 (9757149490,38654705664) (1684317666504777,5699868278390784) (133059414813196831,450283905890997363) (291000940196461468850,984770902183611232881) 78 CollatzConjecture.Row314Shared54Coupons.wallet333 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_53 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (1197534733318771496,4052555153018976267) :=
  chain (p0_36 inv) (purchased inv branch0 (654015538,2415919104) (1684317666504777,5699868278390784) (14784379423688537,50031545098999707) (1197534733318771496,4052555153018976267) 74 CollatzConjecture.Row314Shared54Coupons.wallet242 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_54 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (97000313398820490386,328256967394537077627) :=
  chain (p0_36 inv) (purchased inv branch0 (16391605042,38654705664) (1894857374817874,6412351813189632) (14784379423688537,50031545098999707) (97000313398820490386,328256967394537077627) 75 CollatzConjecture.Row314Shared54Coupons.wallet23 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_55 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (97000313398820490284,328256967394537077627) :=
  chain (p0_36 inv) (purchased inv branch0 (6222652210,38654705664) (3700893310191,12524124635136) (14784379423688537,50031545098999707) (97000313398820490284,328256967394537077627) 66 CollatzConjecture.Row314Shared54Coupons.wallet434 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_56 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (1197534733318771442,4052555153018976267) :=
  chain (p0_36 inv) (flip (purchased inv branch0 (269733682,301989888) (1517597563010262,5135673858195456) (1197534733318771442,4052555153018976267) (14784379423688537,50031545098999707) 55 CollatzConjecture.Row314Shared54Coupons.wallet24 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_57 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (399178244439590458,1350851717672992089) :=
  chain (p0_36 inv) (purchased inv branch0 (975999538,1207959552) (499057086371785,1688849860263936) (14784379423688537,50031545098999707) (399178244439590458,1350851717672992089) 76 CollatzConjecture.Row314Shared54Coupons.wallet35 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_58 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (1197534733318771226,4052555153018976267) :=
  chain (p0_38 inv) (flip (purchased inv branch0 (372019762,1207959552) (51161149120082598,173133498956120064) (1197534733318771226,4052555153018976267) (3592604199956313680,12157665459056928801) 70 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_59 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (7857025385304459538844,26588814358957503287787) :=
  chain (p0_14 inv) (purchased inv branch0 (825412402,1207959552) (68214865493443477,230844665274826752) (3592604199956314376,12157665459056928801) (7857025385304459538844,26588814358957503287787) 72 CollatzConjecture.Row314Shared54Coupons.wallet33 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_60 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (32333437799606827046,109418989131512359209) :=
  chain (p0_1 inv) (purchased inv branch0 (198693347122,309237645312) (14803573240764,50096498540544) (133059414813196832,450283905890997363) (32333437799606827046,109418989131512359209) 71 CollatzConjecture.Row314Shared54Coupons.wallet50 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_61 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (10777812599868942349,36472996377170786403) :=
  chain (p0_60 inv) (flip (purchased inv branch0 (894120062770,1391569403904) (14803573240764,50096498540544) (10777812599868942349,36472996377170786403) (32333437799606827046,109418989131512359209) 70 CollatzConjecture.Row314Common34Coupons.wallet1148 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_62 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3592604199956314115,12157665459056928801) :=
  chain (p0_61 inv) (flip (purchased inv branch0 (1627863346,2415919104) (26949082664076433,91197892454252544) (3592604199956314115,12157665459056928801) (10777812599868942349,36472996377170786403) 78 CollatzConjecture.Row314Shared54Coupons.wallet12 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_63 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (97000313398820488997,328256967394537077627) :=
  chain (p0_15 inv) (purchased inv branch0 (294156082,603979776) (97126244032656827,328683126924509184) (10777812599868943222,36472996377170786403) (97000313398820488997,328256967394537077627) 62 CollatzConjecture.Row314Shared54Coupons.wallet216 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_64 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (547569608284763,1853020188851841) :=
  chain (p0_15 inv) (flip (purchased inv branch0 (81030578482,154618822656) (4386243923189,14843406974976) (547569608284763,1853020188851841) (10777812599868943222,36472996377170786403) 73 CollatzConjecture.Row314Shared54Coupons.wallet19 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_65 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (14784379423688584,50031545098999707) :=
  chain (p0_64 inv) (purchased inv branch0 (903873466162,927712935936) (243680217954,824633720832) (547569608284763,1853020188851841) (14784379423688584,50031545098999707) 73 CollatzConjecture.Row314Shared54Coupons.wallet364 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_66 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (44353138271065739,150094635296999121) :=
  chain (p0_64 inv) (purchased inv branch0 (70029874,1207959552) (46786601847355,158329674399744) (547569608284763,1853020188851841) (44353138271065739,150094635296999121) 71 CollatzConjecture.Row314Shared54Coupons.wallet49 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_67 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (133059414813197185,450283905890997363) :=
  chain (p0_64 inv) (purchased inv branch0 (81030578482,154618822656) (23393300923677,79164837199872) (547569608284763,1853020188851841) (133059414813197185,450283905890997363) 77 CollatzConjecture.Row314Shared54Coupons.wallet19 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_68 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (10777812599868965342,36472996377170786403) :=
  chain (p0_64 inv) (purchased inv branch0 (457870590514,293534171136) (10397022632744,35184372088832) (547569608284763,1853020188851841) (10777812599868965342,36472996377170786403) 72 CollatzConjecture.Row314Exact30ComplementWallets.ray2736 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_69 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (399178244439591191,1350851717672992089) :=
  chain (p0_64 inv) (flip (purchased inv branch0 (797778226,3057647616) (2245756888673040,7599824371187712) (399178244439591191,1350851717672992089) (547569608284763,1853020188851841) 70 CollatzConjecture.Row314Shared54Coupons.wallet119 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_70 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3592604199956317763,12157665459056928801) :=
  chain (p0_64 inv) (flip (purchased inv branch0 (269733682,301989888) (2994342518230717,10133099161583616) (3592604199956317763,12157665459056928801) (547569608284763,1853020188851841) 75 CollatzConjecture.Row314Shared54Coupons.wallet24 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_71 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (1197534733318772300,4052555153018976267) :=
  chain (p0_64 inv) (purchased inv branch0 (1414434610,14495514624) (249528543185893,844424930131968) (547569608284763,1853020188851841) (1197534733318772300,4052555153018976267) 77 CollatzConjecture.Row314Shared54Coupons.wallet22 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_72 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (133059414813196918,450283905890997363) :=
  chain (p0_64 inv) (purchased inv branch0 (14026825522,154618822656) (20794045265491,70368744177664) (547569608284763,1853020188851841) (133059414813196918,450283905890997363) 80 CollatzConjecture.Row314Shared54Coupons.wallet82 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_73 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (399178244439590735,1350851717672992089) :=
  chain (p0_64 inv) (purchased inv branch0 (372019762,1207959552) (998114172743572,3377699720527872) (547569608284763,1853020188851841) (399178244439590735,1350851717672992089) 77 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_74 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (1197534733318772596,4052555153018976267) :=
  chain (p0_64 inv) (purchased inv branch0 (152455474,339738624) (780657182618,2641807540224) (547569608284763,1853020188851841) (1197534733318772596,4052555153018976267) 49 CollatzConjecture.Row314Shared54Coupons.wallet401 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_75 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (10777812599868943382,36472996377170786403) :=
  chain (p0_64 inv) (purchased inv branch0 (372019762,1207959552) (15595533949118,52776558133248) (547569608284763,1853020188851841) (10777812599868943382,36472996377170786403) 71 CollatzConjecture.Row314Shared54Coupons.wallet7 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_76 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (32333437799606826974,109418989131512359209) :=
  chain (p0_57 inv) (purchased inv branch0 (1323505603378,1855425871872) (39476195308705,133590662774784) (399178244439590458,1350851717672992089) (32333437799606826974,109418989131512359209) 75 CollatzConjecture.Row314Common34Coupons.wallet848 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_77 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (1197534733318771223,4052555153018976267) :=
  chain (p0_58 inv) (purchased inv branch0 (109715558194,231928233984) (988019246751,3343537668096) (1197534733318771226,4052555153018976267) (1197534733318771223,4052555153018976267) 54 CollatzConjecture.Row314Shared54Coupons.wallet640 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_78 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3592604199956314310,12157665459056928801) :=
  chain (p0_56 inv) (flip (purchased inv branch0 (797778226,3057647616) (2245756888673036,7599824371187712) (3592604199956314310,12157665459056928801) (1197534733318771442,4052555153018976267) 70 CollatzConjecture.Row314Shared54Coupons.wallet119 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_79 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (10777812599868942932,36472996377170786403) :=
  chain (p0_56 inv) (flip (purchased inv branch0 (64611458866,77309411328) (499057086371785,1688849860263936) (10777812599868942932,36472996377170786403) (1197534733318771442,4052555153018976267) 82 CollatzConjecture.Row314Shared54Coupons.wallet101 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_80 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (10777812599868942926,36472996377170786403) :=
  chain (p0_56 inv) (purchased inv branch0 (486070456114,463856467968) (8772487846378,29686813949952) (1197534733318771442,4052555153018976267) (10777812599868942926,36472996377170786403) 74 CollatzConjecture.Row314Exact30ComplementWallets.ray40 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_81 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (10777812599868942910,36472996377170786403) :=
  chain (p0_56 inv) (purchased inv branch0 (454445362,603979776) (748585629557678,2533274790395904) (1197534733318771442,4052555153018976267) (10777812599868942910,36472996377170786403) 74 CollatzConjecture.Row314Shared54Coupons.wallet0 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_82 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3592604199956314315,12157665459056928801) :=
  chain (p0_56 inv) (purchased inv branch0 (35451117874,48922361856) (315809562469645,1068725302198272) (1197534733318771442,4052555153018976267) (3592604199956314315,12157665459056928801) 68 CollatzConjecture.Row314Shared54Coupons.wallet471 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_83 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (97000313398820491135,328256967394537077627) :=
  chain (p0_53 inv) (purchased inv branch0 (294156082,603979776) (8983027554692145,30399297484750848) (1197534733318771496,4052555153018976267) (97000313398820491135,328256967394537077627) 76 CollatzConjecture.Row314Shared54Coupons.wallet216 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_84 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (32333437799606830268,109418989131512359209) :=
  chain (p0_53 inv) (flip (purchased inv branch0 (21108399922,77309411328) (1684317666504777,5699868278390784) (32333437799606830268,109418989131512359209) (1197534733318771496,4052555153018976267) 79 CollatzConjecture.Row314Shared54Coupons.wallet127 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_85 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3592604199956314472,12157665459056928801) :=
  chain (p0_53 inv) (purchased inv branch0 (6246272818,14495514624) (1894857374817874,6412351813189632) (1197534733318771496,4052555153018976267) (3592604199956314472,12157665459056928801) 72 CollatzConjecture.Row314Shared54Coupons.wallet37 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_86 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (291000940196461471745,984770902183611232881) :=
  chain (p0_53 inv) (purchased inv branch0 (8798305330,19327352832) (355285757778351,1202315964973056) (1197534733318771496,4052555153018976267) (291000940196461471745,984770902183611232881) 70 CollatzConjecture.Row314Common34Coupons.wallet359 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_87 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3592604199956313305,12157665459056928801) :=
  chain (p0_36 inv) (purchased inv branch0 (16391605042,38654705664) (124764271592946,422212465065984) (14784379423688537,50031545098999707) (3592604199956313305,12157665459056928801) 79 CollatzConjecture.Row314Shared54Coupons.wallet23 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_88 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (133059414813196790,450283905890997363) :=
  chain (p0_87 inv) (purchased inv branch0 (36881111602,86973087744) (124764271592946,422212465065984) (3592604199956313305,12157665459056928801) (133059414813196790,450283905890997363) 77 CollatzConjecture.Row314Common34Coupons.wallet447 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_89 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (291000940196461471153,984770902183611232881) :=
  chain (p0_54 inv) (flip (purchased inv branch0 (11669414194,27518828544) (1894857374817874,6412351813189632) (291000940196461471153,984770902183611232881) (97000313398820490386,328256967394537077627) 65 CollatzConjecture.Row314Shared54Coupons.wallet195 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_90 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (873002820589384362533,2954312706550833698643) :=
  chain (p0_36 inv) (purchased inv branch0 (10323136306,927712935936) (149886179062742,507227047723008) (14784379423688537,50031545098999707) (873002820589384362533,2954312706550833698643) 68 CollatzConjecture.Row314Exact62Coupons.wallet261 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_91 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 (upper branch0) (3592604199956314250,12157665459056928801) :=
  chain (p0_90 inv) (flip (purchased inv branch0 (363824434,603979776) (21583609785034849,73040694872113152) (3592604199956314250,12157665459056928801) (873002820589384362533,2954312706550833698643) 63 CollatzConjecture.Row314Shared54Coupons.wallet36 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_92 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (10777812599868943280,36472996377170786403) :=
  chain (p0_52 inv) (purchased inv branch0 (454445362,603979776) (5052952999514331,17099604835172352) (133059414813196831,450283905890997363) (10777812599868943280,36472996377170786403) 72 CollatzConjecture.Row314Shared54Coupons.wallet0 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_93 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (10777812599868944638,36472996377170786403) :=
  chain (p0_39 inv) (purchased inv branch0 (1460530,603979776) (181906307982515966,615585774066204672) (399178244439590543,1350851717672992089) (10777812599868944638,36472996377170786403) 74 CollatzConjecture.Row314Shared54Coupons.wallet5 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_94 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (10777812599868944626,36472996377170786403) :=
  chain (p0_39 inv) (purchased inv branch0 (274287527218,309237645312) (157904781234822,534362651099136) (399178244439590543,1350851717672992089) (10777812599868944626,36472996377170786403) 76 CollatzConjecture.Row314Exact30ComplementWallets.ray428 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_95 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (97000313398820501534,328256967394537077627) :=
  chain (p0_39 inv) (purchased inv branch0 (975999538,1207959552) (90953153991257982,307792887033102336) (399178244439590543,1350851717672992089) (97000313398820501534,328256967394537077627) 74 CollatzConjecture.Row314Shared54Coupons.wallet35 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_96 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (10777812599868944546,36472996377170786403) :=
  chain (p0_40 inv) (flip (purchased inv branch0 (578518066,1207959552) (1065857273335054,3606947894919168) (10777812599868944546,36472996377170786403) (1197534733318771616,4052555153018976267) 66 CollatzConjecture.Row314Shared54Coupons.wallet44 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem p0_97 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (2619008461768153233854,8862938119652501095929) :=
  chain (p0_48 inv) (purchased inv branch0 (13733952562,19327352832) (998114172743571,3377699720527872) (3592604199956314450,12157665459056928801) (2619008461768153233854,8862938119652501095929) 81 CollatzConjecture.Row314Common34Coupons.wallet1317 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_98 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (10777812599868944357,36472996377170786403) :=
  chain (p0_27 inv) (purchased inv branch0 (674009650,1207959552) (2245756888673036,7599824371187712) (44353138271065616,150094635296999121) (10777812599868944357,36472996377170786403) 75 CollatzConjecture.Row314Shared54Coupons.wallet13 (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem p0_99 {P : ℕ → Prop} (inv : Inv P) :
    Rel P branch0 branch0 (32333437799606833070,109418989131512359209) :=
  chain (p0_98 inv) (flip (purchased inv branch0 (32396682034,77309411328) (1684317666504777,5699868278390784) (32333437799606833070,109418989131512359209) (10777812599868944357,36472996377170786403) 79 CollatzConjecture.Row314Shared54Coupons.wallet547 (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem c0_0_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 0 8 :=
  closeLeaf inv (p0_26 inv) (p0_86 inv) 0 8 3 (327376057721019155714,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_4_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4 8 :=
  closeLeaf inv (p0_0 inv) (p0_11 inv) 4 8 3 (2175969418174334567,4052555153018976267)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2 32 :=
  closeLeaf inv (p0_52 inv) (p0_1 inv) 2 32 5 (290707657479897626,4052555153018976267)
    (by decide +kernel) (by decide +kernel)

private theorem c0_18_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 18 8192 :=
  closeLeaf inv (p0_3 inv) (p0_78 inv) 18 8192 13 (2199325827575862263,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_4114_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4114 32768 :=
  closeLeaf inv (p0_50 inv) (p0_1 inv) 4114 32768 15 (1112815748068608327086,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_20498_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 20498 32768 :=
  closeLeaf inv (p0_50 inv) (p0_78 inv) 20498 32768 15 (1848094935964952958350,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_12306_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 12306 16384 :=
  closeLeaf inv (p0_47 inv) (p0_36 inv) 12306 16384 14 (2219033518654489067384,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2066_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2066 16384 :=
  closeLeaf inv (p0_3 inv) (p0_78 inv) 2066 16384 14 (372588077060218005725,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_10258_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 10258 32768 :=
  closeLeaf inv (p0_95 inv) (p0_36 inv) 10258 32768 15 (2774616645503452282580,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_26642_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 26642 32768 :=
  closeLeaf inv (p0_32 inv) (p0_55 inv) 26642 32768 15 (64854771347967325474817,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_6162_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6162 16384 :=
  closeLeaf inv (p0_21 inv) (p0_88 inv) 6162 16384 14 (13718101897505264573,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_14354_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 14354 32768 :=
  closeLeaf inv (p0_3 inv) (p0_78 inv) 14354 32768 15 (3882483910460014919561,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_30738_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 30738 32768 :=
  closeLeaf inv (p0_4 inv) (p0_14 inv) 30738 32768 15 (224476730197729167623174,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1042_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1042 16384 :=
  closeLeaf inv (p0_16 inv) (p0_69 inv) 1042 16384 14 (20882614766754544406,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_9234_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9234 65536 :=
  closeLeaf inv (p0_21 inv) (p0_73 inv) 9234 65536 16 (416274971544051937229,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_42002_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 42002 131072 :=
  closeLeaf inv (p0_13 inv) (p0_15 inv) 42002 131072 17 (76683968655188485854944,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)

private theorem c0_107538_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 107538 262144 :=
  closeLeaf inv (p0_29 inv) (p0_88 inv) 107538 262144 18 (3635808023527726863890,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_238610_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 238610 262144 :=
  closeLeaf inv (p0_5 inv) (p0_56 inv) 238610 262144 18 (217816481250557390120033,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)

private theorem c0_25618_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 25618 32768 :=
  closeLeaf inv (p0_52 inv) (p0_67 inv) 25618 32768 15 (28514892547697786714,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_5138_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5138 16384 :=
  closeLeaf inv (p0_21 inv) (p0_73 inv) 5138 16384 14 (102946856615388813806,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_13330_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 13330 16384 :=
  closeLeaf inv (p0_39 inv) (p0_36 inv) 13330 16384 14 (801226020937972057850,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3090_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3090 16384 :=
  closeLeaf inv (p0_97 inv) (p0_8 inv) 3090 16384 14 (45135842318791254063152,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)

private theorem c0_11282_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 11282 32768 :=
  closeLeaf inv (p0_2 inv) (p0_56 inv) 11282 32768 15 (1017194487247530980606,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_27666_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 27666 65536 :=
  closeLeaf inv (p0_48 inv) (p0_89 inv) 27666 65536 16 (303063627123538161336215,717897987691852588770249)
    (by decide +kernel) (by decide +kernel)

private theorem c0_60434_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 60434 65536 :=
  closeLeaf inv (p0_27 inv) (p0_88 inv) 60434 65536 16 (302703530392987862699,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_7186_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7186 8192 :=
  closeLeaf inv (p0_39 inv) (p0_36 inv) 7186 8192 13 (287957955079411897013,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_530_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 530 1024 :=
  closeLeaf inv (p0_18 inv) (p0_56 inv) 530 1024 10 (509980057712412514541,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_274_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 274 4096 :=
  closeLeaf inv (p0_5 inv) (p0_14 inv) 274 4096 12 (593521497374646839228,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2322_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2322 4096 :=
  closeLeaf inv (p0_92 inv) (p0_12 inv) 2322 4096 12 (15074971671602692161596,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1298_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1298 8192 :=
  closeLeaf inv (p0_3 inv) (p0_56 inv) 1298 8192 13 (468209337881295352202,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_5394_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5394 8192 :=
  closeLeaf inv (p0_40 inv) (p0_36 inv) 5394 8192 13 (216151743461856911282,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3346_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3346 4096 :=
  closeLeaf inv (p0_41 inv) (p0_36 inv) 3346 4096 12 (268175003226445283750,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_786_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 786 65536 :=
  closeLeaf inv (p0_39 inv) (p0_62 inv) 786 65536 16 (11815199738411176919,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_33554_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 33554 65536 :=
  closeLeaf inv (p0_42 inv) (p0_36 inv) 33554 65536 16 (4537805857471951140233,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_17170_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 17170 131072 :=
  closeLeaf inv (p0_39 inv) (p0_62 inv) 17170 131072 17 (387011887926470977709,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_82706_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 82706 131072 :=
  closeLeaf inv (p0_16 inv) (p0_69 inv) 82706 131072 17 (1864168241201887827041,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_49938_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 49938 131072 :=
  closeLeaf inv (p0_42 inv) (p0_36 inv) 49938 131072 17 (10130310581077614621323,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_115474_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 115474 262144 :=
  closeLeaf inv (p0_39 inv) (p0_62 inv) 115474 262144 18 (3904119626759394377537,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_246546_524288 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 246546 524288 :=
  closeLeaf inv (p0_16 inv) (p0_68 inv) 246546 524288 19 (4167794343292822462760,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_508690_1048576 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 508690 1048576 :=
  closeLeaf inv (p0_50 inv) (p0_85 inv) 508690 1048576 20 (38696685314035828548215,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1032978_1048576 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1032978 1048576 :=
  closeLeaf inv (p0_22 inv) (p0_74 inv) 1032978 1048576 20 (8731100761385787053324,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_8978_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 8978 32768 :=
  closeLeaf inv (p0_39 inv) (p0_62 inv) 8978 32768 15 (89941041674241720686,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_25362_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 25362 65536 :=
  closeLeaf inv (p0_27 inv) (p0_62 inv) 25362 65536 16 (127034762685755129750,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_58130_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 58130 65536 :=
  closeLeaf inv (p0_93 inv) (p0_11 inv) 58130 65536 16 (2620469217447213017069,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_4882_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4882 32768 :=
  closeLeaf inv (p0_52 inv) (p0_72 inv) 4882 32768 15 (5434324527769398443,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_21266_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 21266 65536 :=
  closeLeaf inv (p0_50 inv) (p0_14 inv) 21266 65536 16 (958668320012369061581,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_54034_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 54034 65536 :=
  closeLeaf inv (p0_50 inv) (p0_1 inv) 54034 65536 16 (7307474019863357732708,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_13074_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 13074 32768 :=
  closeLeaf inv (p0_32 inv) (p0_14 inv) 13074 32768 15 (3536275390161089095502,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_29458_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 29458 32768 :=
  closeLeaf inv (p0_18 inv) (p0_10 inv) 29458 32768 15 (7967744449987339643465,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2834_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2834 4096 :=
  closeLeaf inv (p0_50 inv) (p0_53 inv) 2834 4096 12 (681428646906384447134,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1810_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1810 65536 :=
  closeLeaf inv (p0_13 inv) (p0_81 inv) 1810 65536 16 (734460617295812765663,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_34578_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 34578 131072 :=
  closeLeaf inv (p0_0 inv) (p0_15 inv) 34578 131072 17 (21043301695161846614336,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_100114_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 100114 131072 :=
  closeLeaf inv (p0_0 inv) (p0_19 inv) 100114 131072 17 (182779569700794304638050,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)

private theorem c0_18194_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 18194 32768 :=
  closeLeaf inv (p0_28 inv) (p0_73 inv) 18194 32768 15 (182263313753955273770,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_10002_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 10002 65536 :=
  closeLeaf inv (p0_21 inv) (p0_73 inv) 10002 65536 16 (150298607857981506545,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_42770_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 42770 131072 :=
  closeLeaf inv (p0_92 inv) (p0_12 inv) 42770 131072 17 (234258339487197406327166,717897987691852588770249)
    (by decide +kernel) (by decide +kernel)

private theorem c0_108306_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 108306 131072 :=
  closeLeaf inv (p0_3 inv) (p0_15 inv) 108306 131072 17 (65911925925902633412476,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_26386_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 26386 32768 :=
  closeLeaf inv (p0_0 inv) (p0_19 inv) 26386 32768 15 (21410532003809752997168,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_5906_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5906 16384 :=
  closeLeaf inv (p0_0 inv) (p0_19 inv) 5906 16384 14 (3195015352974208961534,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_14098_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 14098 16384 :=
  closeLeaf inv (p0_50 inv) (p0_53 inv) 14098 16384 14 (7626484412800459509503,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3858_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3858 8192 :=
  closeLeaf inv (p0_39 inv) (p0_11 inv) 3858 8192 13 (51534520691793736409,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_7954_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7954 8192 :=
  closeLeaf inv (p0_50 inv) (p0_53 inv) 7954 8192 13 (2868588411953847732353,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_146_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 146 2048 :=
  closeLeaf inv (p0_52 inv) (p0_11 inv) 146 2048 11 (2605388322102931523,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1170_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1170 4096 :=
  closeLeaf inv (p0_48 inv) (p0_54 inv) 1170 4096 12 (2532289211048631453974,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3218_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3218 32768 :=
  closeLeaf inv (p0_48 inv) (p0_84 inv) 3218 32768 15 (2611409351578080750728,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_19602_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 19602 65536 :=
  closeLeaf inv (p0_48 inv) (p0_75 inv) 19602 65536 16 (7952908265528416197311,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_52370_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 52370 65536 :=
  closeLeaf inv (p0_41 inv) (p0_58 inv) 52370 65536 16 (2360812827223018649024,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_11410_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 11410 16384 :=
  closeLeaf inv (p0_28 inv) (p0_88 inv) 11410 16384 14 (76202575648703346278,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_7314_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7314 8192 :=
  closeLeaf inv (p0_18 inv) (p0_56 inv) 7314 8192 13 (7913348195263691548925,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_658_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 658 8192 :=
  closeLeaf inv (p0_3 inv) (p0_15 inv) 658 8192 13 (712210973046034408487,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_4754_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4754 8192 :=
  closeLeaf inv (p0_16 inv) (p0_69 inv) 4754 8192 13 (63502222628052900704,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2706_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2706 4096 :=
  closeLeaf inv (p0_28 inv) (p0_72 inv) 2706 4096 12 (8032772298927735755,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1682_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1682 4096 :=
  closeLeaf inv (p0_16 inv) (p0_69 inv) 1682 4096 12 (14980067802490510667,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3730_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3730 8192 :=
  closeLeaf inv (p0_28 inv) (p0_72 inv) 3730 8192 13 (16608282995537951933,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_7826_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7826 16384 :=
  closeLeaf inv (p0_32 inv) (p0_54 inv) 7826 16384 14 (12700922741612959301144,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_16018_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 16018 32768 :=
  closeLeaf inv (p0_27 inv) (p0_88 inv) 16018 32768 15 (160464999512911795958,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_32402_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 32402 65536 :=
  closeLeaf inv (p0_44 inv) (p0_88 inv) 32402 65536 16 (162296741605090167386,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_65170_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 65170 131072 :=
  closeLeaf inv (p0_18 inv) (p0_56 inv) 65170 131072 17 (118981994622709748409434,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)

private theorem c0_130706_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 130706 262144 :=
  closeLeaf inv (p0_32 inv) (p0_83 inv) 130706 262144 18 (119315829619009256602247,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)

private theorem c0_261778_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 261778 262144 :=
  closeLeaf inv (p0_25 inv) (p0_77 inv) 261778 262144 18 (8850573860530297088789,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_402_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 402 8192 :=
  closeLeaf inv (p0_94 inv) (p0_36 inv) 402 8192 13 (16120153955810879603,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_4498_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4498 65536 :=
  closeLeaf inv (p0_32 inv) (p0_80 inv) 4498 65536 16 (202779717359714345717,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_37266_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 37266 65536 :=
  closeLeaf inv (p0_32 inv) (p0_75 inv) 37266 65536 16 (5039808211905393585116,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_20882_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 20882 32768 :=
  closeLeaf inv (p0_32 inv) (p0_85 inv) 20882 32768 15 (5648147363984536622267,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_12690_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 12690 16384 :=
  closeLeaf inv (p0_13 inv) (p0_56 inv) 12690 16384 14 (6864825668142822696566,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2450_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2450 8192 :=
  closeLeaf inv (p0_52 inv) (p0_11 inv) 2450 8192 13 (32728131934815049670,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_6546_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6546 16384 :=
  closeLeaf inv (p0_94 inv) (p0_36 inv) 6546 16384 14 (393469319252570531735,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_14738_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 14738 32768 :=
  closeLeaf inv (p0_32 inv) (p0_56 inv) 14738 32768 15 (1328782155516564222260,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_31122_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 31122 32768 :=
  closeLeaf inv (p0_2 inv) (p0_19 inv) 31122 32768 15 (25253446579127829644231,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1426_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1426 16384 :=
  closeLeaf inv (p0_16 inv) (p0_66 inv) 1426 16384 14 (3175126382229334130,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_9618_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9618 16384 :=
  closeLeaf inv (p0_5 inv) (p0_80 inv) 9618 16384 14 (1734341590235992913693,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_5522_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5522 16384 :=
  closeLeaf inv (p0_22 inv) (p0_73 inv) 5522 16384 14 (110640379288698276563,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_13714_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 13714 16384 :=
  closeLeaf inv (p0_2 inv) (p0_80 inv) 13714 16384 14 (824306588957900446118,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3474_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3474 16384 :=
  closeLeaf inv (p0_16 inv) (p0_65 inv) 3474 16384 14 (2578083643125227477,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_11666_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 11666 131072 :=
  closeLeaf inv (p0_21 inv) (p0_69 inv) 11666 131072 17 (29217092757706210085,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_77202_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 77202 262144 :=
  closeLeaf inv (p0_40 inv) (p0_88 inv) 77202 262144 18 (2610165282142159110113,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_208274_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 208274 262144 :=
  closeLeaf inv (p0_0 inv) (p0_80 inv) 208274 262144 18 (63374709077715686922686,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_44434_524288 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 44434 524288 :=
  closeLeaf inv (p0_46 inv) (p0_88 inv) 44434 524288 19 (751149008592798236561,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_306578_1048576 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 306578 1048576 :=
  closeLeaf inv (p0_0 inv) (p0_15 inv) 306578 1048576 20 (69965343923657158591085,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)

private theorem c0_830866_1048576 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 830866 1048576 :=
  closeLeaf inv (p0_21 inv) (p0_69 inv) 830866 1048576 20 (7022778094035774940232,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_175506_524288 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 175506 524288 :=
  closeLeaf inv (p0_21 inv) (p0_73 inv) 175506 524288 19 (329653726500658167839,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_437650_524288 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 437650 524288 :=
  closeLeaf inv (p0_5 inv) (p0_63 inv) 437650 524288 19 (599266560464906098739069,717897987691852588770249)
    (by decide +kernel) (by decide +kernel)

private theorem c0_109970_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 109970 131072 :=
  closeLeaf inv (p0_0 inv) (p0_80 inv) 109970 131072 17 (22308195282592330482617,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_28050_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 28050 32768 :=
  closeLeaf inv (p0_52 inv) (p0_73 inv) 28050 32768 15 (93665618242697793050,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_7570_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7570 32768 :=
  closeLeaf inv (p0_16 inv) (p0_65 inv) 7570 32768 15 (8426250011834189516,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_23954_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 23954 32768 :=
  closeLeaf inv (p0_21 inv) (p0_69 inv) 23954 32768 15 (79988244601258748150,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_15762_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 15762 65536 :=
  closeLeaf inv (p0_46 inv) (p0_36 inv) 15762 65536 16 (710552213798138887673,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_48530_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 48530 65536 :=
  closeLeaf inv (p0_21 inv) (p0_66 inv) 48530 65536 16 (81026243224946508779,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_32146_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 32146 32768 :=
  closeLeaf inv (p0_96 inv) (p0_36 inv) 32146 32768 15 (2898260780871694624667,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_914_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 914 4096 :=
  closeLeaf inv (p0_92 inv) (p0_19 inv) 914 4096 12 (1978355578570350135473,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2962_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2962 4096 :=
  closeLeaf inv (p0_50 inv) (p0_1 inv) 2962 4096 12 (712202737599622298162,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1938_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1938 8192 :=
  closeLeaf inv (p0_92 inv) (p0_19 inv) 1938 8192 13 (6291135162725213114183,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_6034_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6034 8192 :=
  closeLeaf inv (p0_48 inv) (p0_75 inv) 6034 8192 13 (2176171371355996084232,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3986_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3986 16384 :=
  closeLeaf inv (p0_24 inv) (p0_88 inv) 3986 16384 14 (26622096198486808511,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_12178_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 12178 32768 :=
  closeLeaf inv (p0_21 inv) (p0_71 inv) 12178 32768 15 (365992158439093446524,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_28562_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 28562 65536 :=
  closeLeaf inv (p0_48 inv) (p0_53 inv) 28562 65536 16 (3862699242889045783313,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_61330_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 61330 65536 :=
  closeLeaf inv (p0_99 inv) (p0_36 inv) 61330 65536 16 (24882504908145888993842,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_8082_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 8082 8192 :=
  closeLeaf inv (p0_50 inv) (p0_1 inv) 8082 8192 13 (2914749547993704508895,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_82_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 82 32768 :=
  closeLeaf inv (p0_0 inv) (p0_58 inv) 82 32768 15 (2473212125221331255,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_16466_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 16466 32768 :=
  closeLeaf inv (p0_0 inv) (p0_11 inv) 16466 32768 15 (1484575989651080843087,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_8274_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 8274 65536 :=
  closeLeaf inv (p0_0 inv) (p0_79 inv) 8274 65536 16 (372998906506686209213,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_41042_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 41042 65536 :=
  closeLeaf inv (p0_0 inv) (p0_11 inv) 41042 65536 16 (5550465779346309175604,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_24658_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 24658 131072 :=
  closeLeaf inv (p0_7 inv) (p0_59 inv) 24658 131072 17 (405169846806131844046883,2153693963075557766310747)
    (by decide +kernel) (by decide +kernel)

private theorem c0_90194_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 90194 262144 :=
  closeLeaf inv (p0_0 inv) (p0_79 inv) 90194 262144 18 (9148252026814263748163,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_221266_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 221266 262144 :=
  closeLeaf inv (p0_0 inv) (p0_11 inv) 221266 262144 18 (67327977618879046176170,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_57426_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 57426 65536 :=
  closeLeaf inv (p0_22 inv) (p0_73 inv) 57426 65536 16 (862911145473270494402,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_4178_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4178 131072 :=
  closeLeaf inv (p0_16 inv) (p0_69 inv) 4178 131072 17 (94177181173629551537,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_69714_2097152 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 69714 2097152 :=
  closeLeaf inv (p0_22 inv) (p0_74 inv) 69714 2097152 21 (7954876018148297404313,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1118290_2097152 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1118290 2097152 :=
  closeLeaf inv (p0_22 inv) (p0_73 inv) 1118290 2097152 21 (42534846877819020733118,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_594002_2097152 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 594002 2097152 :=
  closeLeaf inv (p0_43 inv) (p0_58 inv) 594002 2097152 21 (22593236108600893267268,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1642578_4194304 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1642578 4194304 :=
  closeLeaf inv (p0_22 inv) (p0_74 inv) 1642578 4194304 22 (281144059411667166895313,717897987691852588770249)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3739730_4194304 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3739730 4194304 :=
  closeLeaf inv (p0_22 inv) (p0_73 inv) 3739730 4194304 22 (213364351085864487093479,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)

private theorem c0_331858_524288 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 331858 524288 :=
  closeLeaf inv (p0_48 inv) (p0_89 inv) 331858 524288 19 (454407506063705863236485,717897987691852588770249)
    (by decide +kernel) (by decide +kernel)

private theorem c0_200786_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 200786 262144 :=
  closeLeaf inv (p0_0 inv) (p0_14 inv) 200786 262144 18 (20365408084499460447698,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_36946_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 36946 131072 :=
  closeLeaf inv (p0_22 inv) (p0_74 inv) 36946 131072 17 (832755357811337976191,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_102482_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 102482 131072 :=
  closeLeaf inv (p0_22 inv) (p0_73 inv) 102482 131072 17 (769970570362251608504,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_20562_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 20562 32768 :=
  closeLeaf inv (p0_50 inv) (p0_11 inv) 20562 32768 15 (5561595233909805166253,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_12370_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 12370 32768 :=
  closeLeaf inv (p0_45 inv) (p0_1 inv) 12370 32768 15 (3345860703996679892273,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_28754_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 28754 32768 :=
  closeLeaf inv (p0_16 inv) (p0_69 inv) 28754 32768 15 (288049250511960386681,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2130_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2130 32768 :=
  closeLeaf inv (p0_48 inv) (p0_11 inv) 2130 32768 15 (576192541605273299792,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_18514_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 18514 32768 :=
  closeLeaf inv (p0_48 inv) (p0_14 inv) 18514 32768 15 (1669220533810507949252,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_10322_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 10322 16384 :=
  closeLeaf inv (p0_0 inv) (p0_14 inv) 10322 16384 14 (1861284714345599049182,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_6226_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6226 16384 :=
  closeLeaf inv (p0_22 inv) (p0_70 inv) 6226 16384 14 (41581723618810763873,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_14418_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 14418 65536 :=
  closeLeaf inv (p0_48 inv) (p0_85 inv) 14418 65536 16 (5849691504712441816148,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_47186_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 47186 65536 :=
  closeLeaf inv (p0_0 inv) (p0_14 inv) 47186 65536 16 (19144098684191193460040,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_30802_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 30802 131072 :=
  closeLeaf inv (p0_0 inv) (p0_14 inv) 30802 131072 17 (18745342641677726457140,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_96338_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 96338 131072 :=
  closeLeaf inv (p0_17 inv) (p0_10 inv) 96338 131072 17 (1582971232863077497498085,2153693963075557766310747)
    (by decide +kernel) (by decide +kernel)

private theorem c0_63570_524288 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 63570 524288 :=
  closeLeaf inv (p0_48 inv) (p0_11 inv) 63570 524288 19 (9671738352723963480746,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_325714_524288 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 325714 524288 :=
  closeLeaf inv (p0_48 inv) (p0_58 inv) 325714 524288 19 (16518319963720072804142,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_194642_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 194642 262144 :=
  closeLeaf inv (p0_0 inv) (p0_14 inv) 194642 262144 18 (177680094731652545679512,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)

private theorem c0_129106_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 129106 131072 :=
  closeLeaf inv (p0_22 inv) (p0_67 inv) 129106 131072 17 (107778017763144182243,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1106_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1106 32768 :=
  closeLeaf inv (p0_3 inv) (p0_1 inv) 1106 32768 15 (33247302818459182283,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_17490_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 17490 32768 :=
  closeLeaf inv (p0_28 inv) (p0_88 inv) 17490 32768 15 (58403639323362755414,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_9298_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9298 16384 :=
  closeLeaf inv (p0_3 inv) (p0_53 inv) 9298 16384 14 (558880056728723981006,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_5202_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5202 8192 :=
  closeLeaf inv (p0_50 inv) (p0_53 inv) 5202 8192 13 (1876123987096927036715,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3154_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3154 16384 :=
  closeLeaf inv (p0_0 inv) (p0_15 inv) 3154 16384 14 (1706318715688827918077,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_11346_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 11346 16384 :=
  closeLeaf inv (p0_50 inv) (p0_53 inv) 11346 16384 14 (6137787775515078466046,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_7250_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7250 32768 :=
  closeLeaf inv (p0_0 inv) (p0_15 inv) 7250 32768 15 (5883079868402929788089,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_23634_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 23634 65536 :=
  closeLeaf inv (p0_50 inv) (p0_53 inv) 23634 65536 16 (28766230571822522147984,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_56402_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 56402 262144 :=
  closeLeaf inv (p0_3 inv) (p0_1 inv) 56402 262144 18 (1906929225284966029991,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_187474_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 187474 262144 :=
  closeLeaf inv (p0_3 inv) (p0_38 inv) 187474 262144 18 (2112799428370405525985,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_121938_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 121938 262144 :=
  closeLeaf inv (p0_31 inv) (p0_53 inv) 121938 262144 18 (111311921390348465207270,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)

private theorem c0_253010_1048576 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 253010 1048576 :=
  closeLeaf inv (p0_27 inv) (p0_88 inv) 253010 1048576 20 (712844401252028487662,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_777298_1048576 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 777298 1048576 :=
  closeLeaf inv (p0_27 inv) (p0_72 inv) 777298 1048576 20 (6570002263582336010951,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_515154_524288 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 515154 524288 :=
  closeLeaf inv (p0_23 inv) (p0_88 inv) 515154 524288 19 (2902845155779473824645,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_15442_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 15442 32768 :=
  closeLeaf inv (p0_43 inv) (p0_36 inv) 15442 32768 15 (4176761152714101870020,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_31826_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 31826 32768 :=
  closeLeaf inv (p0_50 inv) (p0_53 inv) 31826 32768 15 (25824690637621057253936,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_594_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 594 1024 :=
  closeLeaf inv (p0_3 inv) (p0_15 inv) 594 1024 10 (571528239098888216600,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_338_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 338 8192 :=
  closeLeaf inv (p0_0 inv) (p0_75 inv) 338 8192 13 (40666939194123176048,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_4434_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4434 16384 :=
  closeLeaf inv (p0_0 inv) (p0_76 inv) 4434 16384 14 (88842065047654798748,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_12626_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 12626 16384 :=
  closeLeaf inv (p0_0 inv) (p0_11 inv) 12626 16384 14 (758911646234770012685,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2386_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2386 8192 :=
  closeLeaf inv (p0_3 inv) (p0_15 inv) 2386 8192 13 (7745210947980701575229,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_6482_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6482 32768 :=
  closeLeaf inv (p0_0 inv) (p0_75 inv) 6482 32768 15 (1753301510621621101595,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_22866_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 22866 32768 :=
  closeLeaf inv (p0_0 inv) (p0_14 inv) 22866 32768 15 (2061590190149290549853,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_14674_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 14674 65536 :=
  closeLeaf inv (p0_0 inv) (p0_75 inv) 14674 65536 16 (5953554060802119563366,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_47442_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 47442 65536 :=
  closeLeaf inv (p0_0 inv) (p0_14 inv) 47442 65536 16 (6415987080093623735753,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_31058_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 31058 131072 :=
  closeLeaf inv (p0_39 inv) (p0_11 inv) 31058 131072 17 (233347363898916581210,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_96594_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 96594 262144 :=
  closeLeaf inv (p0_16 inv) (p0_64 inv) 96594 262144 18 (1493277397100251436,4052555153018976267)
    (by decide +kernel) (by decide +kernel)

private theorem c0_227666_524288 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 227666 524288 :=
  closeLeaf inv (p0_0 inv) (p0_14 inv) 227666 524288 19 (103913100818340755904758,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)

private theorem c0_489810_524288 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 489810 524288 :=
  closeLeaf inv (p0_0 inv) (p0_75 inv) 489810 524288 19 (670688296300948562099399,717897987691852588770249)
    (by decide +kernel) (by decide +kernel)

private theorem c0_63826_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 63826 65536 :=
  closeLeaf inv (p0_94 inv) (p0_11 inv) 63826 65536 16 (959080178889638778860,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1362_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1362 4096 :=
  closeLeaf inv (p0_3 inv) (p0_15 inv) 1362 4096 12 (2947739435407342442837,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3410_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3410 16384 :=
  closeLeaf inv (p0_13 inv) (p0_14 inv) 3410 16384 14 (1844802123808398247700,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_11602_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 11602 65536 :=
  closeLeaf inv (p0_22 inv) (p0_72 inv) 11602 65536 16 (19371207356897064185,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_44370_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 44370 131072 :=
  closeLeaf inv (p0_40 inv) (p0_36 inv) 44370 131072 17 (3000268427867456373443,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_109906_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 109906 262144 :=
  closeLeaf inv (p0_0 inv) (p0_82 inv) 109906 262144 18 (11147606231540560382108,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_240978_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 240978 262144 :=
  closeLeaf inv (p0_5 inv) (p0_56 inv) 240978 262144 18 (73326040233057936078002,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_27986_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 27986 32768 :=
  closeLeaf inv (p0_3 inv) (p0_14 inv) 27986 32768 15 (7569604651643574945797,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_7506_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7506 32768 :=
  closeLeaf inv (p0_3 inv) (p0_19 inv) 7506 32768 15 (6090804980582285282525,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_23890_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 23890 32768 :=
  closeLeaf inv (p0_13 inv) (p0_14 inv) 23890 32768 15 (19385212160061036926417,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_15698_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 15698 65536 :=
  closeLeaf inv (p0_43 inv) (p0_36 inv) 15698 65536 16 (2123001428386943517416,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_48466_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 48466 65536 :=
  closeLeaf inv (p0_7 inv) (p0_56 inv) 48466 65536 16 (58990234393918746588383,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_32082_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 32082 65536 :=
  closeLeaf inv (p0_3 inv) (p0_88 inv) 32082 65536 16 (1446245319433356263798,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_64850_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 64850 65536 :=
  closeLeaf inv (p0_48 inv) (p0_75 inv) 64850 65536 16 (78931845163136874054233,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_850_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 850 16384 :=
  closeLeaf inv (p0_39 inv) (p0_58 inv) 850 16384 14 (5678617810033271006,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_9042_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9042 131072 :=
  closeLeaf inv (p0_30 inv) (p0_1 inv) 9042 131072 17 (1834288913414604562289,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_74578_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 74578 131072 :=
  closeLeaf inv (p0_5 inv) (p0_91 inv) 74578 131072 17 (15128696092893356206178,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_41810_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 41810 65536 :=
  closeLeaf inv (p0_48 inv) (p0_1 inv) 41810 65536 16 (1884776111811995640941,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_25426_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 25426 32768 :=
  closeLeaf inv (p0_16 inv) (p0_65 inv) 25426 32768 15 (28301183584550301638,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_4946_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4946 8192 :=
  closeLeaf inv (p0_5 inv) (p0_14 inv) 4946 8192 13 (5351405145051640450886,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2898_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2898 4096 :=
  closeLeaf inv (p0_48 inv) (p0_75 inv) 2898 4096 12 (2090447076759010117940,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1874_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1874 2048 :=
  closeLeaf inv (p0_3 inv) (p0_15 inv) 1874 2048 11 (2703737800242603386552,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_210_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 210 8192 :=
  closeLeaf inv (p0_2 inv) (p0_14 inv) 210 8192 13 (25279893847504250534,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_4306_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4306 8192 :=
  closeLeaf inv (p0_3 inv) (p0_15 inv) 4306 8192 13 (4658988104453788802768,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2258_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2258 4096 :=
  closeLeaf inv (p0_0 inv) (p0_14 inv) 2258 4096 12 (542945238786814117508,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1234_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1234 2048 :=
  closeLeaf inv (p0_13 inv) (p0_14 inv) 1234 2048 11 (593505026481822618575,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_722_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 722 4096 :=
  closeLeaf inv (p0_2 inv) (p0_11 inv) 722 4096 12 (57885383489319968393,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2770_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2770 16384 :=
  closeLeaf inv (p0_2 inv) (p0_1 inv) 2770 16384 14 (55503466796647126802,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_10962_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 10962 16384 :=
  closeLeaf inv (p0_2 inv) (p0_88 inv) 10962 16384 14 (73210650164638555205,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_6866_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6866 16384 :=
  closeLeaf inv (p0_13 inv) (p0_14 inv) 6866 16384 14 (11142984400267793092868,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_15058_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 15058 32768 :=
  closeLeaf inv (p0_2 inv) (p0_88 inv) 15058 32768 15 (150848096171274967511,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_31442_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 31442 32768 :=
  closeLeaf inv (p0_2 inv) (p0_1 inv) 31442 32768 15 (944929739605630518974,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1746_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1746 4096 :=
  closeLeaf inv (p0_13 inv) (p0_14 inv) 1746 4096 12 (1259546628041588140193,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3794_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3794 4096 :=
  closeLeaf inv (p0_52 inv) (p0_1 inv) 3794 4096 12 (101359369678407592205,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_466_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 466 4096 :=
  closeLeaf inv (p0_25 inv) (p0_36 inv) 466 4096 12 (37369323027161401043,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2514_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2514 4096 :=
  closeLeaf inv (p0_25 inv) (p0_11 inv) 2514 4096 12 (67165935574809979952,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1490_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1490 4096 :=
  closeLeaf inv (p0_2 inv) (p0_14 inv) 1490 4096 12 (358300694627387011343,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3538_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3538 4096 :=
  closeLeaf inv (p0_3 inv) (p0_9 inv) 3538 4096 12 (7656175311472733650049,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_978_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 978 16384 :=
  closeLeaf inv (p0_25 inv) (p0_36 inv) 978 16384 14 (58801082963608901810,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_9170_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9170 16384 :=
  closeLeaf inv (p0_25 inv) (p0_14 inv) 9170 16384 14 (183728844685138172750,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_5074_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5074 16384 :=
  closeLeaf inv (p0_2 inv) (p0_75 inv) 5074 16384 14 (914981425528535130086,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_13266_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 13266 65536 :=
  closeLeaf inv (p0_3 inv) (p0_20 inv) 13266 65536 16 (16146930006926675860997,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_46034_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 46034 65536 :=
  closeLeaf inv (p0_25 inv) (p0_36 inv) 46034 65536 16 (6225572393929214532524,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_29650_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 29650 32768 :=
  closeLeaf inv (p0_2 inv) (p0_57 inv) 29650 32768 15 (891075080892464279675,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3026_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3026 4096 :=
  closeLeaf inv (p0_48 inv) (p0_14 inv) 3026 4096 12 (242529927648747074558,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2002_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2002 2048 :=
  closeLeaf inv (p0_2 inv) (p0_14 inv) 2002 2048 11 (320931371600225610302,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_50_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 50 512 :=
  closeLeaf inv (p0_48 inv) (p0_11 inv) 50 512 9 (10748599403076610919,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_306_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 306 2048 :=
  closeLeaf inv (p0_26 inv) (p0_86 inv) 306 2048 11 (107367638632377984656543,717897987691852588770249)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1330_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1330 2048 :=
  closeLeaf inv (p0_27 inv) (p0_73 inv) 1330 2048 11 (23691339352654792415,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_818_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 818 4096 :=
  closeLeaf inv (p0_26 inv) (p0_86 inv) 818 4096 12 (430263203333011697773658,2153693963075557766310747)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2866_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2866 8192 :=
  closeLeaf inv (p0_40 inv) (p0_58 inv) 2866 8192 13 (38284564976649661661,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_6962_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6962 8192 :=
  closeLeaf inv (p0_34 inv) (p0_14 inv) 6962 8192 13 (22597556468804619427385,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1842_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1842 16384 :=
  closeLeaf inv (p0_26 inv) (p0_86 inv) 1842 16384 14 (2179545061729277563540526,19383245667680019896796723)
    (by decide +kernel) (by decide +kernel)

private theorem c0_10034_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 10034 16384 :=
  closeLeaf inv (p0_48 inv) (p0_79 inv) 10034 16384 14 (603117812100253391858,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_5938_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5938 8192 :=
  closeLeaf inv (p0_0 inv) (p0_19 inv) 5938 8192 13 (6424651557978310505474,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3890_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3890 8192 :=
  closeLeaf inv (p0_48 inv) (p0_79 inv) 3890 8192 13 (155885815854266119685,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_7986_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7986 8192 :=
  closeLeaf inv (p0_26 inv) (p0_86 inv) 7986 8192 13 (6298841458072856683226198,6461081889226673298932241)
    (by decide +kernel) (by decide +kernel)

private theorem c0_178_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 178 1024 :=
  closeLeaf inv (p0_48 inv) (p0_11 inv) 178 1024 10 (57155020028932051082,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_690_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 690 32768 :=
  closeLeaf inv (p0_0 inv) (p0_56 inv) 690 32768 15 (62235985422993915908,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_17074_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 17074 32768 :=
  closeLeaf inv (p0_6 inv) (p0_14 inv) 17074 32768 15 (41563593144857090661185,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)

private theorem c0_8882_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 8882 16384 :=
  closeLeaf inv (p0_28 inv) (p0_36 inv) 8882 16384 14 (177958702680156075683,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_4786_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4786 8192 :=
  closeLeaf inv (p0_33 inv) (p0_12 inv) 4786 8192 13 (419442371677076380647599,717897987691852588770249)
    (by decide +kernel) (by decide +kernel)

private theorem c0_2738_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2738 16384 :=
  closeLeaf inv (p0_46 inv) (p0_36 inv) 2738 16384 14 (164587019721614014718,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_10930_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 10930 16384 :=
  closeLeaf inv (p0_24 inv) (p0_1 inv) 10930 16384 14 (72996941201491070129,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_6834_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6834 8192 :=
  closeLeaf inv (p0_28 inv) (p0_1 inv) 6834 8192 13 (91284387837225960653,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1714_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1714 2048 :=
  closeLeaf inv (p0_25 inv) (p0_1 inv) 1714 2048 11 (91590078520122944588,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_434_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 434 512 :=
  closeLeaf inv (p0_32 inv) (p0_11 inv) 434 512 9 (278438523755132640977,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_114_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 114 2048 :=
  closeLeaf inv (p0_34 inv) (p0_14 inv) 114 2048 11 (164875318050480676778,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1138_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1138 4096 :=
  closeLeaf inv (p0_2 inv) (p0_11 inv) 1138 4096 12 (821015835662948763053,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3186_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3186 4096 :=
  closeLeaf inv (p0_2 inv) (p0_15 inv) 3186 4096 12 (766057396312788537458,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_626_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 626 1024 :=
  closeLeaf inv (p0_0 inv) (p0_15 inv) 626 1024 10 (602302329792126067628,984770902183611232881)
    (by decide +kernel) (by decide +kernel)

private theorem c0_370_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 370 2048 :=
  closeLeaf inv (p0_22 inv) (p0_73 inv) 370 2048 11 (19783866902567958866,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1394_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1394 4096 :=
  closeLeaf inv (p0_0 inv) (p0_15 inv) 1394 4096 12 (3016981139467127607650,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3442_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3442 8192 :=
  closeLeaf inv (p0_92 inv) (p0_11 inv) 3442 8192 13 (1241408366548896359270,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_7538_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7538 8192 :=
  closeLeaf inv (p0_28 inv) (p0_36 inv) 7538 8192 13 (302062746647145912068,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_882_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 882 1024 :=
  closeLeaf inv (p0_2 inv) (p0_11 inv) 882 1024 10 (282831685112676291950,328256967394537077627)
    (by decide +kernel) (by decide +kernel)

private theorem c0_242_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 242 512 :=
  closeLeaf inv (p0_2 inv) (p0_11 inv) 242 512 9 (51780720327393745622,109418989131512359209)
    (by decide +kernel) (by decide +kernel)

private theorem c0_498_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 498 512 :=
  closeLeaf inv (p0_22 inv) (p0_73 inv) 498 512 9 (11832246099238880585,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_10_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 10 16 :=
  closeLeaf inv (p0_0 inv) (p0_11 inv) 10 16 4 (7823078674407850151,12157665459056928801)
    (by decide +kernel) (by decide +kernel)

private theorem c0_6_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6 8 :=
  closeLeaf inv (p0_0 inv) (p0_15 inv) 6 8 3 (28701973857861707705,36472996377170786403)
    (by decide +kernel) (by decide +kernel)

private theorem c0_1_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1 4 :=
  closeLeaf inv (p0_26 inv) (p0_86 inv) 1 4 2 (956828881785054528470,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)

private theorem c0_3_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3 4 :=
  closeLeaf inv (p0_0 inv) (p0_11 inv) 3 4 2 (1112933349364641689,1350851717672992089)
    (by decide +kernel) (by decide +kernel)

private theorem c0_0_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 0 4 :=
  halves 0 4 (c0_0_8 inv) (c0_4_8 inv)

private theorem c0_4114_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4114 16384 :=
  halves 4114 16384 (c0_4114_32768 inv) (c0_20498_32768 inv)

private theorem c0_4114_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4114 8192 :=
  halves 4114 8192 (c0_4114_16384 inv) (c0_12306_16384 inv)

private theorem c0_18_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 18 4096 :=
  halves 18 4096 (c0_18_8192 inv) (c0_4114_8192 inv)

private theorem c0_10258_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 10258 16384 :=
  halves 10258 16384 (c0_10258_32768 inv) (c0_26642_32768 inv)

private theorem c0_2066_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2066 8192 :=
  halves 2066 8192 (c0_2066_16384 inv) (c0_10258_16384 inv)

private theorem c0_14354_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 14354 16384 :=
  halves 14354 16384 (c0_14354_32768 inv) (c0_30738_32768 inv)

private theorem c0_6162_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6162 8192 :=
  halves 6162 8192 (c0_6162_16384 inv) (c0_14354_16384 inv)

private theorem c0_2066_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2066 4096 :=
  halves 2066 4096 (c0_2066_8192 inv) (c0_6162_8192 inv)

private theorem c0_18_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 18 2048 :=
  halves 18 2048 (c0_18_4096 inv) (c0_2066_4096 inv)

private theorem c0_107538_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 107538 131072 :=
  halves 107538 131072 (c0_107538_262144 inv) (c0_238610_262144 inv)

private theorem c0_42002_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 42002 65536 :=
  halves 42002 65536 (c0_42002_131072 inv) (c0_107538_131072 inv)

private theorem c0_9234_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9234 32768 :=
  halves 9234 32768 (c0_9234_65536 inv) (c0_42002_65536 inv)

private theorem c0_9234_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9234 16384 :=
  halves 9234 16384 (c0_9234_32768 inv) (c0_25618_32768 inv)

private theorem c0_1042_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1042 8192 :=
  halves 1042 8192 (c0_1042_16384 inv) (c0_9234_16384 inv)

private theorem c0_5138_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5138 8192 :=
  halves 5138 8192 (c0_5138_16384 inv) (c0_13330_16384 inv)

private theorem c0_1042_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1042 4096 :=
  halves 1042 4096 (c0_1042_8192 inv) (c0_5138_8192 inv)

private theorem c0_27666_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 27666 32768 :=
  halves 27666 32768 (c0_27666_65536 inv) (c0_60434_65536 inv)

private theorem c0_11282_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 11282 16384 :=
  halves 11282 16384 (c0_11282_32768 inv) (c0_27666_32768 inv)

private theorem c0_3090_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3090 8192 :=
  halves 3090 8192 (c0_3090_16384 inv) (c0_11282_16384 inv)

private theorem c0_3090_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3090 4096 :=
  halves 3090 4096 (c0_3090_8192 inv) (c0_7186_8192 inv)

private theorem c0_1042_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1042 2048 :=
  halves 1042 2048 (c0_1042_4096 inv) (c0_3090_4096 inv)

private theorem c0_18_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 18 1024 :=
  halves 18 1024 (c0_18_2048 inv) (c0_1042_2048 inv)

private theorem c0_18_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 18 512 :=
  halves 18 512 (c0_18_1024 inv) (c0_530_1024 inv)

private theorem c0_274_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 274 2048 :=
  halves 274 2048 (c0_274_4096 inv) (c0_2322_4096 inv)

private theorem c0_1298_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1298 4096 :=
  halves 1298 4096 (c0_1298_8192 inv) (c0_5394_8192 inv)

private theorem c0_1298_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1298 2048 :=
  halves 1298 2048 (c0_1298_4096 inv) (c0_3346_4096 inv)

private theorem c0_274_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 274 1024 :=
  halves 274 1024 (c0_274_2048 inv) (c0_1298_2048 inv)

private theorem c0_786_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 786 32768 :=
  halves 786 32768 (c0_786_65536 inv) (c0_33554_65536 inv)

private theorem c0_17170_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 17170 65536 :=
  halves 17170 65536 (c0_17170_131072 inv) (c0_82706_131072 inv)

private theorem c0_508690_524288 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 508690 524288 :=
  halves 508690 524288 (c0_508690_1048576 inv) (c0_1032978_1048576 inv)

private theorem c0_246546_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 246546 262144 :=
  halves 246546 262144 (c0_246546_524288 inv) (c0_508690_524288 inv)

private theorem c0_115474_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 115474 131072 :=
  halves 115474 131072 (c0_115474_262144 inv) (c0_246546_262144 inv)

private theorem c0_49938_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 49938 65536 :=
  halves 49938 65536 (c0_49938_131072 inv) (c0_115474_131072 inv)

private theorem c0_17170_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 17170 32768 :=
  halves 17170 32768 (c0_17170_65536 inv) (c0_49938_65536 inv)

private theorem c0_786_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 786 16384 :=
  halves 786 16384 (c0_786_32768 inv) (c0_17170_32768 inv)

private theorem c0_25362_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 25362 32768 :=
  halves 25362 32768 (c0_25362_65536 inv) (c0_58130_65536 inv)

private theorem c0_8978_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 8978 16384 :=
  halves 8978 16384 (c0_8978_32768 inv) (c0_25362_32768 inv)

private theorem c0_786_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 786 8192 :=
  halves 786 8192 (c0_786_16384 inv) (c0_8978_16384 inv)

private theorem c0_21266_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 21266 32768 :=
  halves 21266 32768 (c0_21266_65536 inv) (c0_54034_65536 inv)

private theorem c0_4882_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4882 16384 :=
  halves 4882 16384 (c0_4882_32768 inv) (c0_21266_32768 inv)

private theorem c0_13074_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 13074 16384 :=
  halves 13074 16384 (c0_13074_32768 inv) (c0_29458_32768 inv)

private theorem c0_4882_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4882 8192 :=
  halves 4882 8192 (c0_4882_16384 inv) (c0_13074_16384 inv)

private theorem c0_786_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 786 4096 :=
  halves 786 4096 (c0_786_8192 inv) (c0_4882_8192 inv)

private theorem c0_786_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 786 2048 :=
  halves 786 2048 (c0_786_4096 inv) (c0_2834_4096 inv)

private theorem c0_34578_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 34578 65536 :=
  halves 34578 65536 (c0_34578_131072 inv) (c0_100114_131072 inv)

private theorem c0_1810_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1810 32768 :=
  halves 1810 32768 (c0_1810_65536 inv) (c0_34578_65536 inv)

private theorem c0_1810_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1810 16384 :=
  halves 1810 16384 (c0_1810_32768 inv) (c0_18194_32768 inv)

private theorem c0_42770_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 42770 65536 :=
  halves 42770 65536 (c0_42770_131072 inv) (c0_108306_131072 inv)

private theorem c0_10002_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 10002 32768 :=
  halves 10002 32768 (c0_10002_65536 inv) (c0_42770_65536 inv)

private theorem c0_10002_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 10002 16384 :=
  halves 10002 16384 (c0_10002_32768 inv) (c0_26386_32768 inv)

private theorem c0_1810_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1810 8192 :=
  halves 1810 8192 (c0_1810_16384 inv) (c0_10002_16384 inv)

private theorem c0_5906_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5906 8192 :=
  halves 5906 8192 (c0_5906_16384 inv) (c0_14098_16384 inv)

private theorem c0_1810_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1810 4096 :=
  halves 1810 4096 (c0_1810_8192 inv) (c0_5906_8192 inv)

private theorem c0_3858_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3858 4096 :=
  halves 3858 4096 (c0_3858_8192 inv) (c0_7954_8192 inv)

private theorem c0_1810_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1810 2048 :=
  halves 1810 2048 (c0_1810_4096 inv) (c0_3858_4096 inv)

private theorem c0_786_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 786 1024 :=
  halves 786 1024 (c0_786_2048 inv) (c0_1810_2048 inv)

private theorem c0_274_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 274 512 :=
  halves 274 512 (c0_274_1024 inv) (c0_786_1024 inv)

private theorem c0_18_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 18 256 :=
  halves 18 256 (c0_18_512 inv) (c0_274_512 inv)

private theorem c0_19602_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 19602 32768 :=
  halves 19602 32768 (c0_19602_65536 inv) (c0_52370_65536 inv)

private theorem c0_3218_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3218 16384 :=
  halves 3218 16384 (c0_3218_32768 inv) (c0_19602_32768 inv)

private theorem c0_3218_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3218 8192 :=
  halves 3218 8192 (c0_3218_16384 inv) (c0_11410_16384 inv)

private theorem c0_3218_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3218 4096 :=
  halves 3218 4096 (c0_3218_8192 inv) (c0_7314_8192 inv)

private theorem c0_1170_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1170 2048 :=
  halves 1170 2048 (c0_1170_4096 inv) (c0_3218_4096 inv)

private theorem c0_146_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 146 1024 :=
  halves 146 1024 (c0_146_2048 inv) (c0_1170_2048 inv)

private theorem c0_658_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 658 4096 :=
  halves 658 4096 (c0_658_8192 inv) (c0_4754_8192 inv)

private theorem c0_658_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 658 2048 :=
  halves 658 2048 (c0_658_4096 inv) (c0_2706_4096 inv)

private theorem c0_130706_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 130706 131072 :=
  halves 130706 131072 (c0_130706_262144 inv) (c0_261778_262144 inv)

private theorem c0_65170_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 65170 65536 :=
  halves 65170 65536 (c0_65170_131072 inv) (c0_130706_131072 inv)

private theorem c0_32402_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 32402 32768 :=
  halves 32402 32768 (c0_32402_65536 inv) (c0_65170_65536 inv)

private theorem c0_16018_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 16018 16384 :=
  halves 16018 16384 (c0_16018_32768 inv) (c0_32402_32768 inv)

private theorem c0_7826_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7826 8192 :=
  halves 7826 8192 (c0_7826_16384 inv) (c0_16018_16384 inv)

private theorem c0_3730_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3730 4096 :=
  halves 3730 4096 (c0_3730_8192 inv) (c0_7826_8192 inv)

private theorem c0_1682_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1682 2048 :=
  halves 1682 2048 (c0_1682_4096 inv) (c0_3730_4096 inv)

private theorem c0_658_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 658 1024 :=
  halves 658 1024 (c0_658_2048 inv) (c0_1682_2048 inv)

private theorem c0_146_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 146 512 :=
  halves 146 512 (c0_146_1024 inv) (c0_658_1024 inv)

private theorem c0_4498_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4498 32768 :=
  halves 4498 32768 (c0_4498_65536 inv) (c0_37266_65536 inv)

private theorem c0_4498_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4498 16384 :=
  halves 4498 16384 (c0_4498_32768 inv) (c0_20882_32768 inv)

private theorem c0_4498_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4498 8192 :=
  halves 4498 8192 (c0_4498_16384 inv) (c0_12690_16384 inv)

private theorem c0_402_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 402 4096 :=
  halves 402 4096 (c0_402_8192 inv) (c0_4498_8192 inv)

private theorem c0_14738_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 14738 16384 :=
  halves 14738 16384 (c0_14738_32768 inv) (c0_31122_32768 inv)

private theorem c0_6546_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6546 8192 :=
  halves 6546 8192 (c0_6546_16384 inv) (c0_14738_16384 inv)

private theorem c0_2450_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2450 4096 :=
  halves 2450 4096 (c0_2450_8192 inv) (c0_6546_8192 inv)

private theorem c0_402_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 402 2048 :=
  halves 402 2048 (c0_402_4096 inv) (c0_2450_4096 inv)

private theorem c0_1426_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1426 8192 :=
  halves 1426 8192 (c0_1426_16384 inv) (c0_9618_16384 inv)

private theorem c0_5522_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5522 8192 :=
  halves 5522 8192 (c0_5522_16384 inv) (c0_13714_16384 inv)

private theorem c0_1426_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1426 4096 :=
  halves 1426 4096 (c0_1426_8192 inv) (c0_5522_8192 inv)

private theorem c0_77202_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 77202 131072 :=
  halves 77202 131072 (c0_77202_262144 inv) (c0_208274_262144 inv)

private theorem c0_11666_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 11666 65536 :=
  halves 11666 65536 (c0_11666_131072 inv) (c0_77202_131072 inv)

private theorem c0_306578_524288 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 306578 524288 :=
  halves 306578 524288 (c0_306578_1048576 inv) (c0_830866_1048576 inv)

private theorem c0_44434_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 44434 262144 :=
  halves 44434 262144 (c0_44434_524288 inv) (c0_306578_524288 inv)

private theorem c0_175506_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 175506 262144 :=
  halves 175506 262144 (c0_175506_524288 inv) (c0_437650_524288 inv)

private theorem c0_44434_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 44434 131072 :=
  halves 44434 131072 (c0_44434_262144 inv) (c0_175506_262144 inv)

private theorem c0_44434_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 44434 65536 :=
  halves 44434 65536 (c0_44434_131072 inv) (c0_109970_131072 inv)

private theorem c0_11666_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 11666 32768 :=
  halves 11666 32768 (c0_11666_65536 inv) (c0_44434_65536 inv)

private theorem c0_11666_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 11666 16384 :=
  halves 11666 16384 (c0_11666_32768 inv) (c0_28050_32768 inv)

private theorem c0_3474_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3474 8192 :=
  halves 3474 8192 (c0_3474_16384 inv) (c0_11666_16384 inv)

private theorem c0_7570_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7570 16384 :=
  halves 7570 16384 (c0_7570_32768 inv) (c0_23954_32768 inv)

private theorem c0_15762_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 15762 32768 :=
  halves 15762 32768 (c0_15762_65536 inv) (c0_48530_65536 inv)

private theorem c0_15762_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 15762 16384 :=
  halves 15762 16384 (c0_15762_32768 inv) (c0_32146_32768 inv)

private theorem c0_7570_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7570 8192 :=
  halves 7570 8192 (c0_7570_16384 inv) (c0_15762_16384 inv)

private theorem c0_3474_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3474 4096 :=
  halves 3474 4096 (c0_3474_8192 inv) (c0_7570_8192 inv)

private theorem c0_1426_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1426 2048 :=
  halves 1426 2048 (c0_1426_4096 inv) (c0_3474_4096 inv)

private theorem c0_402_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 402 1024 :=
  halves 402 1024 (c0_402_2048 inv) (c0_1426_2048 inv)

private theorem c0_914_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 914 2048 :=
  halves 914 2048 (c0_914_4096 inv) (c0_2962_4096 inv)

private theorem c0_1938_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1938 4096 :=
  halves 1938 4096 (c0_1938_8192 inv) (c0_6034_8192 inv)

private theorem c0_28562_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 28562 32768 :=
  halves 28562 32768 (c0_28562_65536 inv) (c0_61330_65536 inv)

private theorem c0_12178_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 12178 16384 :=
  halves 12178 16384 (c0_12178_32768 inv) (c0_28562_32768 inv)

private theorem c0_3986_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3986 8192 :=
  halves 3986 8192 (c0_3986_16384 inv) (c0_12178_16384 inv)

private theorem c0_3986_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3986 4096 :=
  halves 3986 4096 (c0_3986_8192 inv) (c0_8082_8192 inv)

private theorem c0_1938_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1938 2048 :=
  halves 1938 2048 (c0_1938_4096 inv) (c0_3986_4096 inv)

private theorem c0_914_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 914 1024 :=
  halves 914 1024 (c0_914_2048 inv) (c0_1938_2048 inv)

private theorem c0_402_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 402 512 :=
  halves 402 512 (c0_402_1024 inv) (c0_914_1024 inv)

private theorem c0_146_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 146 256 :=
  halves 146 256 (c0_146_512 inv) (c0_402_512 inv)

private theorem c0_18_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 18 128 :=
  halves 18 128 (c0_18_256 inv) (c0_146_256 inv)

private theorem c0_82_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 82 16384 :=
  halves 82 16384 (c0_82_32768 inv) (c0_16466_32768 inv)

private theorem c0_8274_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 8274 32768 :=
  halves 8274 32768 (c0_8274_65536 inv) (c0_41042_65536 inv)

private theorem c0_90194_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 90194 131072 :=
  halves 90194 131072 (c0_90194_262144 inv) (c0_221266_262144 inv)

private theorem c0_24658_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 24658 65536 :=
  halves 24658 65536 (c0_24658_131072 inv) (c0_90194_131072 inv)

private theorem c0_24658_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 24658 32768 :=
  halves 24658 32768 (c0_24658_65536 inv) (c0_57426_65536 inv)

private theorem c0_8274_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 8274 16384 :=
  halves 8274 16384 (c0_8274_32768 inv) (c0_24658_32768 inv)

private theorem c0_82_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 82 8192 :=
  halves 82 8192 (c0_82_16384 inv) (c0_8274_16384 inv)

private theorem c0_69714_1048576 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 69714 1048576 :=
  halves 69714 1048576 (c0_69714_2097152 inv) (c0_1118290_2097152 inv)

private theorem c0_1642578_2097152 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1642578 2097152 :=
  halves 1642578 2097152 (c0_1642578_4194304 inv) (c0_3739730_4194304 inv)

private theorem c0_594002_1048576 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 594002 1048576 :=
  halves 594002 1048576 (c0_594002_2097152 inv) (c0_1642578_2097152 inv)

private theorem c0_69714_524288 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 69714 524288 :=
  halves 69714 524288 (c0_69714_1048576 inv) (c0_594002_1048576 inv)

private theorem c0_69714_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 69714 262144 :=
  halves 69714 262144 (c0_69714_524288 inv) (c0_331858_524288 inv)

private theorem c0_69714_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 69714 131072 :=
  halves 69714 131072 (c0_69714_262144 inv) (c0_200786_262144 inv)

private theorem c0_4178_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4178 65536 :=
  halves 4178 65536 (c0_4178_131072 inv) (c0_69714_131072 inv)

private theorem c0_36946_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 36946 65536 :=
  halves 36946 65536 (c0_36946_131072 inv) (c0_102482_131072 inv)

private theorem c0_4178_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4178 32768 :=
  halves 4178 32768 (c0_4178_65536 inv) (c0_36946_65536 inv)

private theorem c0_4178_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4178 16384 :=
  halves 4178 16384 (c0_4178_32768 inv) (c0_20562_32768 inv)

private theorem c0_12370_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 12370 16384 :=
  halves 12370 16384 (c0_12370_32768 inv) (c0_28754_32768 inv)

private theorem c0_4178_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4178 8192 :=
  halves 4178 8192 (c0_4178_16384 inv) (c0_12370_16384 inv)

private theorem c0_82_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 82 4096 :=
  halves 82 4096 (c0_82_8192 inv) (c0_4178_8192 inv)

private theorem c0_2130_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2130 16384 :=
  halves 2130 16384 (c0_2130_32768 inv) (c0_18514_32768 inv)

private theorem c0_2130_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2130 8192 :=
  halves 2130 8192 (c0_2130_16384 inv) (c0_10322_16384 inv)

private theorem c0_14418_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 14418 32768 :=
  halves 14418 32768 (c0_14418_65536 inv) (c0_47186_65536 inv)

private theorem c0_30802_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 30802 65536 :=
  halves 30802 65536 (c0_30802_131072 inv) (c0_96338_131072 inv)

private theorem c0_63570_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 63570 262144 :=
  halves 63570 262144 (c0_63570_524288 inv) (c0_325714_524288 inv)

private theorem c0_63570_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 63570 131072 :=
  halves 63570 131072 (c0_63570_262144 inv) (c0_194642_262144 inv)

private theorem c0_63570_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 63570 65536 :=
  halves 63570 65536 (c0_63570_131072 inv) (c0_129106_131072 inv)

private theorem c0_30802_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 30802 32768 :=
  halves 30802 32768 (c0_30802_65536 inv) (c0_63570_65536 inv)

private theorem c0_14418_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 14418 16384 :=
  halves 14418 16384 (c0_14418_32768 inv) (c0_30802_32768 inv)

private theorem c0_6226_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6226 8192 :=
  halves 6226 8192 (c0_6226_16384 inv) (c0_14418_16384 inv)

private theorem c0_2130_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2130 4096 :=
  halves 2130 4096 (c0_2130_8192 inv) (c0_6226_8192 inv)

private theorem c0_82_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 82 2048 :=
  halves 82 2048 (c0_82_4096 inv) (c0_2130_4096 inv)

private theorem c0_1106_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1106 16384 :=
  halves 1106 16384 (c0_1106_32768 inv) (c0_17490_32768 inv)

private theorem c0_1106_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1106 8192 :=
  halves 1106 8192 (c0_1106_16384 inv) (c0_9298_16384 inv)

private theorem c0_1106_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1106 4096 :=
  halves 1106 4096 (c0_1106_8192 inv) (c0_5202_8192 inv)

private theorem c0_3154_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3154 8192 :=
  halves 3154 8192 (c0_3154_16384 inv) (c0_11346_16384 inv)

private theorem c0_56402_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 56402 131072 :=
  halves 56402 131072 (c0_56402_262144 inv) (c0_187474_262144 inv)

private theorem c0_253010_524288 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 253010 524288 :=
  halves 253010 524288 (c0_253010_1048576 inv) (c0_777298_1048576 inv)

private theorem c0_253010_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 253010 262144 :=
  halves 253010 262144 (c0_253010_524288 inv) (c0_515154_524288 inv)

private theorem c0_121938_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 121938 131072 :=
  halves 121938 131072 (c0_121938_262144 inv) (c0_253010_262144 inv)

private theorem c0_56402_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 56402 65536 :=
  halves 56402 65536 (c0_56402_131072 inv) (c0_121938_131072 inv)

private theorem c0_23634_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 23634 32768 :=
  halves 23634 32768 (c0_23634_65536 inv) (c0_56402_65536 inv)

private theorem c0_7250_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7250 16384 :=
  halves 7250 16384 (c0_7250_32768 inv) (c0_23634_32768 inv)

private theorem c0_15442_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 15442 16384 :=
  halves 15442 16384 (c0_15442_32768 inv) (c0_31826_32768 inv)

private theorem c0_7250_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7250 8192 :=
  halves 7250 8192 (c0_7250_16384 inv) (c0_15442_16384 inv)

private theorem c0_3154_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3154 4096 :=
  halves 3154 4096 (c0_3154_8192 inv) (c0_7250_8192 inv)

private theorem c0_1106_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1106 2048 :=
  halves 1106 2048 (c0_1106_4096 inv) (c0_3154_4096 inv)

private theorem c0_82_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 82 1024 :=
  halves 82 1024 (c0_82_2048 inv) (c0_1106_2048 inv)

private theorem c0_82_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 82 512 :=
  halves 82 512 (c0_82_1024 inv) (c0_594_1024 inv)

private theorem c0_4434_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 4434 8192 :=
  halves 4434 8192 (c0_4434_16384 inv) (c0_12626_16384 inv)

private theorem c0_338_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 338 4096 :=
  halves 338 4096 (c0_338_8192 inv) (c0_4434_8192 inv)

private theorem c0_6482_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6482 16384 :=
  halves 6482 16384 (c0_6482_32768 inv) (c0_22866_32768 inv)

private theorem c0_14674_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 14674 32768 :=
  halves 14674 32768 (c0_14674_65536 inv) (c0_47442_65536 inv)

private theorem c0_227666_262144 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 227666 262144 :=
  halves 227666 262144 (c0_227666_524288 inv) (c0_489810_524288 inv)

private theorem c0_96594_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 96594 131072 :=
  halves 96594 131072 (c0_96594_262144 inv) (c0_227666_262144 inv)

private theorem c0_31058_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 31058 65536 :=
  halves 31058 65536 (c0_31058_131072 inv) (c0_96594_131072 inv)

private theorem c0_31058_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 31058 32768 :=
  halves 31058 32768 (c0_31058_65536 inv) (c0_63826_65536 inv)

private theorem c0_14674_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 14674 16384 :=
  halves 14674 16384 (c0_14674_32768 inv) (c0_31058_32768 inv)

private theorem c0_6482_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6482 8192 :=
  halves 6482 8192 (c0_6482_16384 inv) (c0_14674_16384 inv)

private theorem c0_2386_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2386 4096 :=
  halves 2386 4096 (c0_2386_8192 inv) (c0_6482_8192 inv)

private theorem c0_338_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 338 2048 :=
  halves 338 2048 (c0_338_4096 inv) (c0_2386_4096 inv)

private theorem c0_109906_131072 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 109906 131072 :=
  halves 109906 131072 (c0_109906_262144 inv) (c0_240978_262144 inv)

private theorem c0_44370_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 44370 65536 :=
  halves 44370 65536 (c0_44370_131072 inv) (c0_109906_131072 inv)

private theorem c0_11602_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 11602 32768 :=
  halves 11602 32768 (c0_11602_65536 inv) (c0_44370_65536 inv)

private theorem c0_11602_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 11602 16384 :=
  halves 11602 16384 (c0_11602_32768 inv) (c0_27986_32768 inv)

private theorem c0_3410_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3410 8192 :=
  halves 3410 8192 (c0_3410_16384 inv) (c0_11602_16384 inv)

private theorem c0_7506_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7506 16384 :=
  halves 7506 16384 (c0_7506_32768 inv) (c0_23890_32768 inv)

private theorem c0_15698_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 15698 32768 :=
  halves 15698 32768 (c0_15698_65536 inv) (c0_48466_65536 inv)

private theorem c0_32082_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 32082 32768 :=
  halves 32082 32768 (c0_32082_65536 inv) (c0_64850_65536 inv)

private theorem c0_15698_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 15698 16384 :=
  halves 15698 16384 (c0_15698_32768 inv) (c0_32082_32768 inv)

private theorem c0_7506_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 7506 8192 :=
  halves 7506 8192 (c0_7506_16384 inv) (c0_15698_16384 inv)

private theorem c0_3410_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3410 4096 :=
  halves 3410 4096 (c0_3410_8192 inv) (c0_7506_8192 inv)

private theorem c0_1362_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1362 2048 :=
  halves 1362 2048 (c0_1362_4096 inv) (c0_3410_4096 inv)

private theorem c0_338_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 338 1024 :=
  halves 338 1024 (c0_338_2048 inv) (c0_1362_2048 inv)

private theorem c0_9042_65536 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9042 65536 :=
  halves 9042 65536 (c0_9042_131072 inv) (c0_74578_131072 inv)

private theorem c0_9042_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9042 32768 :=
  halves 9042 32768 (c0_9042_65536 inv) (c0_41810_65536 inv)

private theorem c0_9042_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 9042 16384 :=
  halves 9042 16384 (c0_9042_32768 inv) (c0_25426_32768 inv)

private theorem c0_850_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 850 8192 :=
  halves 850 8192 (c0_850_16384 inv) (c0_9042_16384 inv)

private theorem c0_850_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 850 4096 :=
  halves 850 4096 (c0_850_8192 inv) (c0_4946_8192 inv)

private theorem c0_850_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 850 2048 :=
  halves 850 2048 (c0_850_4096 inv) (c0_2898_4096 inv)

private theorem c0_850_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 850 1024 :=
  halves 850 1024 (c0_850_2048 inv) (c0_1874_2048 inv)

private theorem c0_338_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 338 512 :=
  halves 338 512 (c0_338_1024 inv) (c0_850_1024 inv)

private theorem c0_82_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 82 256 :=
  halves 82 256 (c0_82_512 inv) (c0_338_512 inv)

private theorem c0_210_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 210 4096 :=
  halves 210 4096 (c0_210_8192 inv) (c0_4306_8192 inv)

private theorem c0_210_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 210 2048 :=
  halves 210 2048 (c0_210_4096 inv) (c0_2258_4096 inv)

private theorem c0_210_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 210 1024 :=
  halves 210 1024 (c0_210_2048 inv) (c0_1234_2048 inv)

private theorem c0_2770_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2770 8192 :=
  halves 2770 8192 (c0_2770_16384 inv) (c0_10962_16384 inv)

private theorem c0_15058_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 15058 16384 :=
  halves 15058 16384 (c0_15058_32768 inv) (c0_31442_32768 inv)

private theorem c0_6866_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 6866 8192 :=
  halves 6866 8192 (c0_6866_16384 inv) (c0_15058_16384 inv)

private theorem c0_2770_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2770 4096 :=
  halves 2770 4096 (c0_2770_8192 inv) (c0_6866_8192 inv)

private theorem c0_722_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 722 2048 :=
  halves 722 2048 (c0_722_4096 inv) (c0_2770_4096 inv)

private theorem c0_1746_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1746 2048 :=
  halves 1746 2048 (c0_1746_4096 inv) (c0_3794_4096 inv)

private theorem c0_722_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 722 1024 :=
  halves 722 1024 (c0_722_2048 inv) (c0_1746_2048 inv)

private theorem c0_210_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 210 512 :=
  halves 210 512 (c0_210_1024 inv) (c0_722_1024 inv)

private theorem c0_466_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 466 2048 :=
  halves 466 2048 (c0_466_4096 inv) (c0_2514_4096 inv)

private theorem c0_1490_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1490 2048 :=
  halves 1490 2048 (c0_1490_4096 inv) (c0_3538_4096 inv)

private theorem c0_466_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 466 1024 :=
  halves 466 1024 (c0_466_2048 inv) (c0_1490_2048 inv)

private theorem c0_978_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 978 8192 :=
  halves 978 8192 (c0_978_16384 inv) (c0_9170_16384 inv)

private theorem c0_13266_32768 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 13266 32768 :=
  halves 13266 32768 (c0_13266_65536 inv) (c0_46034_65536 inv)

private theorem c0_13266_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 13266 16384 :=
  halves 13266 16384 (c0_13266_32768 inv) (c0_29650_32768 inv)

private theorem c0_5074_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 5074 8192 :=
  halves 5074 8192 (c0_5074_16384 inv) (c0_13266_16384 inv)

private theorem c0_978_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 978 4096 :=
  halves 978 4096 (c0_978_8192 inv) (c0_5074_8192 inv)

private theorem c0_978_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 978 2048 :=
  halves 978 2048 (c0_978_4096 inv) (c0_3026_4096 inv)

private theorem c0_978_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 978 1024 :=
  halves 978 1024 (c0_978_2048 inv) (c0_2002_2048 inv)

private theorem c0_466_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 466 512 :=
  halves 466 512 (c0_466_1024 inv) (c0_978_1024 inv)

private theorem c0_210_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 210 256 :=
  halves 210 256 (c0_210_512 inv) (c0_466_512 inv)

private theorem c0_82_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 82 128 :=
  halves 82 128 (c0_82_256 inv) (c0_210_256 inv)

private theorem c0_18_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 18 64 :=
  halves 18 64 (c0_18_128 inv) (c0_82_128 inv)

private theorem c0_306_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 306 1024 :=
  halves 306 1024 (c0_306_2048 inv) (c0_1330_2048 inv)

private theorem c0_2866_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2866 4096 :=
  halves 2866 4096 (c0_2866_8192 inv) (c0_6962_8192 inv)

private theorem c0_818_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 818 2048 :=
  halves 818 2048 (c0_818_4096 inv) (c0_2866_4096 inv)

private theorem c0_1842_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1842 8192 :=
  halves 1842 8192 (c0_1842_16384 inv) (c0_10034_16384 inv)

private theorem c0_1842_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1842 4096 :=
  halves 1842 4096 (c0_1842_8192 inv) (c0_5938_8192 inv)

private theorem c0_3890_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3890 4096 :=
  halves 3890 4096 (c0_3890_8192 inv) (c0_7986_8192 inv)

private theorem c0_1842_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1842 2048 :=
  halves 1842 2048 (c0_1842_4096 inv) (c0_3890_4096 inv)

private theorem c0_818_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 818 1024 :=
  halves 818 1024 (c0_818_2048 inv) (c0_1842_2048 inv)

private theorem c0_306_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 306 512 :=
  halves 306 512 (c0_306_1024 inv) (c0_818_1024 inv)

private theorem c0_50_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 50 256 :=
  halves 50 256 (c0_50_512 inv) (c0_306_512 inv)

private theorem c0_690_16384 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 690 16384 :=
  halves 690 16384 (c0_690_32768 inv) (c0_17074_32768 inv)

private theorem c0_690_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 690 8192 :=
  halves 690 8192 (c0_690_16384 inv) (c0_8882_16384 inv)

private theorem c0_690_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 690 4096 :=
  halves 690 4096 (c0_690_8192 inv) (c0_4786_8192 inv)

private theorem c0_2738_8192 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2738 8192 :=
  halves 2738 8192 (c0_2738_16384 inv) (c0_10930_16384 inv)

private theorem c0_2738_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2738 4096 :=
  halves 2738 4096 (c0_2738_8192 inv) (c0_6834_8192 inv)

private theorem c0_690_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 690 2048 :=
  halves 690 2048 (c0_690_4096 inv) (c0_2738_4096 inv)

private theorem c0_690_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 690 1024 :=
  halves 690 1024 (c0_690_2048 inv) (c0_1714_2048 inv)

private theorem c0_178_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 178 512 :=
  halves 178 512 (c0_178_1024 inv) (c0_690_1024 inv)

private theorem c0_178_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 178 256 :=
  halves 178 256 (c0_178_512 inv) (c0_434_512 inv)

private theorem c0_50_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 50 128 :=
  halves 50 128 (c0_50_256 inv) (c0_178_256 inv)

private theorem c0_1138_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1138 2048 :=
  halves 1138 2048 (c0_1138_4096 inv) (c0_3186_4096 inv)

private theorem c0_114_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 114 1024 :=
  halves 114 1024 (c0_114_2048 inv) (c0_1138_2048 inv)

private theorem c0_114_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 114 512 :=
  halves 114 512 (c0_114_1024 inv) (c0_626_1024 inv)

private theorem c0_3442_4096 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 3442 4096 :=
  halves 3442 4096 (c0_3442_8192 inv) (c0_7538_8192 inv)

private theorem c0_1394_2048 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 1394 2048 :=
  halves 1394 2048 (c0_1394_4096 inv) (c0_3442_4096 inv)

private theorem c0_370_1024 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 370 1024 :=
  halves 370 1024 (c0_370_2048 inv) (c0_1394_2048 inv)

private theorem c0_370_512 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 370 512 :=
  halves 370 512 (c0_370_1024 inv) (c0_882_1024 inv)

private theorem c0_114_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 114 256 :=
  halves 114 256 (c0_114_512 inv) (c0_370_512 inv)

private theorem c0_242_256 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 242 256 :=
  halves 242 256 (c0_242_512 inv) (c0_498_512 inv)

private theorem c0_114_128 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 114 128 :=
  halves 114 128 (c0_114_256 inv) (c0_242_256 inv)

private theorem c0_50_64 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 50 64 :=
  halves 50 64 (c0_50_128 inv) (c0_114_128 inv)

private theorem c0_18_32 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 18 32 :=
  halves 18 32 (c0_18_64 inv) (c0_50_64 inv)

private theorem c0_2_16 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2 16 :=
  halves 2 16 (c0_2_32 inv) (c0_18_32 inv)

private theorem c0_2_8 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2 8 :=
  halves 2 8 (c0_2_16 inv) (c0_10_16 inv)

private theorem c0_2_4 {P : ℕ → Prop} (inv : Inv P) :
    Covers (GoodAt P branch0 branch0 (upper branch0)) 2 4 :=
  halves 2 4 (c0_2_8 inv) (c0_6_8 inv)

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
end CollatzConjecture.Row314B02H11Incidence2
