import Collatz.Community.Ledger.Row314B02OddPaths

namespace CollatzConjecture.Row314B02OddCover
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

/-- The original Carry at j=1+2u. -/
def buyer : Line := (137409700791505042,138663194171277312)

inductive Slot where
  | w0
  | w9
  | w14
  | w18
  | w20
  | w22
  | w27
  | w32
  | w34
  | w48
  | w54
  | w57
  | w71
  | w82
  | w83
  | w86
  | w87
  | w91
  | w92
  | w94
  | w120
  | w123
  | w174
  | w219
  | w228
  | w244
  | w398
  | w458
  | w463
  | w487
  | w499
  | w582
  | w991
  | w1236
  | w1344
  | w1516
  | w2869
  | w3995
  | w4677
  | w4777
  | w5792
  | w7257
  | w7596
  | w11083

def wallet : Slot → Line
  | .w0 => (269733682,301989888)
  | .w9 => (372019762,1207959552)
  | .w14 => (1627863346,2415919104)
  | .w18 => (2600556850,38654705664)
  | .w20 => (454445362,603979776)
  | .w22 => (161613874,301989888)
  | .w27 => (1414434610,14495514624)
  | .w32 => (37674436402,38654705664)
  | .w34 => (3999368242,4831838208)
  | .w48 => (975999538,1207959552)
  | .w54 => (825412402,1207959552)
  | .w57 => (412706098,603979776)
  | .w71 => (33142546738,38654705664)
  | .w82 => (70029874,1207959552)
  | .w83 => (363824434,603979776)
  | .w86 => (674009650,1207959552)
  | .w87 => (578518066,1207959552)
  | .w91 => (152455474,603979776)
  | .w92 => (1493970994,4831838208)
  | .w94 => (76687321906,77309411328)
  | .w120 => (11934093106,38654705664)
  | .w123 => (127701418546,309237645312)
  | .w174 => (152455474,339738624)
  | .w219 => (5042746162,19327352832)
  | .w228 => (50960129842,309237645312)
  | .w244 => (2666778418,4831838208)
  | .w398 => (654015538,2415919104)
  | .w458 => (37025155378,77309411328)
  | .w463 => (47681708338,48922361856)
  | .w487 => (267076974898,618475290624)
  | .w499 => (5704726834,9663676416)
  | .w582 => (107067702322,154618822656)
  | .w991 => (38665594162,38654705664)
  | .w1236 => (72793043506,73383542784)
  | .w1344 => (2521372978,9663676416)
  | .w1516 => (26421285682,115964116992)
  | .w2869 => (140469654322,231928233984)
  | .w3995 => (42997609522,260919263232)
  | .w4677 => (36702106930,36691771392)
  | .w4777 => (9037378178866,4174708211712)
  | .w5792 => (1498036884274,1855425871872)
  | .w7257 => (16064508579634,19791209299968)
  | .w7596 => (519738974002,260919263232)
  | .w11083 => (34692083506,77309411328)

def Book := ∀ s : Slot, Stock (wallet s)

structure PaidNodes (P : ℕ → Prop) : Prop where
  n0 : Rel P buyer buyer (4015920694352196886,4052555153018976267)
  n1 : Rel P buyer (upper buyer) (4015920694352196887,4052555153018976267)
  n6 : Rel P buyer (upper buyer) (36143286249169771976,36472996377170786403)
  n12 : Rel P buyer (upper buyer) (12047762083056590639,12157665459056928801)
  n15 : Rel P buyer (upper buyer) (148737803494525805,150094635296999121)
  n27 : Rel P buyer (upper buyer) (8782818558548254575257,8862938119652501095929)
  n37 : Rel P buyer buyer (12047762083056590636,12157665459056928801)
  n53 : Rel P buyer (upper buyer) (36143286249169771204,36472996377170786403)
  n54 : Rel P buyer (upper buyer) (12047762083056590258,12157665459056928801)
  n58 : Rel P buyer (upper buyer) (975868728727583842589,984770902183611232881)
  n83 : Rel P buyer (upper buyer) (12047762083056590152,12157665459056928801)
  n86 : Rel P buyer (upper buyer) (446213410483577414,450283905890997363)
  n111 : Rel P buyer buyer (49579267831508603,50031545098999707)
  n129 : Rel P buyer (upper buyer) (36143286249169770776,36472996377170786403)
  n134 : Rel P buyer buyer (4015920694352196848,4052555153018976267)
  n153 : Rel P buyer buyer (446213410483577426,450283905890997363)
  n161 : Rel P buyer buyer (108429858747509313622,109418989131512359209)
  n165 : Rel P buyer buyer (4015920694352196800,4052555153018976267)
  n177 : Rel P buyer buyer (148737803494525807,150094635296999121)
  n180 : Rel P buyer buyer (12047762083056590279,12157665459056928801)
  n185 : Rel P buyer buyer (108429858747509312287,109418989131512359209)
  n187 : Rel P buyer buyer (325289576242527936047,328256967394537077627)
  n189 : Rel P buyer buyer (36143286249169770554,36472996377170786403)
  n219 : Rel P buyer buyer (446213410483577422,450283905890997363)
  n232 : Rel P buyer buyer (4015920694352196779,4052555153018976267)
  n240 : Rel P buyer buyer (148737803494525811,150094635296999121)
  n265 : Rel P buyer (upper buyer) (36143286249169770515,36472996377170786403)
  n268 : Rel P buyer (upper buyer) (26348455675644762684431,26588814358957503287787)
  n270 : Rel P buyer (upper buyer) (975868728727583803063,984770902183611232881)
  n275 : Rel P buyer buyer (325289576242527937807,328256967394537077627)
  n280 : Rel P buyer buyer (4015920694352196763,4052555153018976267)
  n297 : Rel P buyer (upper buyer) (325289576242527934373,328256967394537077627)
  n299 : Rel P buyer (upper buyer) (4015920694352196721,4052555153018976267)
  n301 : Rel P buyer (upper buyer) (36143286249169770479,36472996377170786403)
  n321 : Rel P buyer buyer (2927606186182751414417,2954312706550833698643)
  n342 : Rel P buyer buyer (36143286249169772057,36472996377170786403)
  n353 : Rel P buyer buyer (12047762083056590218,12157665459056928801)
  n370 : Rel P buyer buyer (4015920694352196863,4052555153018976267)
  n418 : Rel P buyer buyer (975868728727583822848,984770902183611232881)
  n441 : Rel P buyer buyer (12047762083056590393,12157665459056928801)
  n468 : Rel P buyer buyer (108429858747509311459,109418989131512359209)
  n524 : Rel P buyer buyer (36143286249169770653,36472996377170786403)
  n558 : Rel P buyer buyer (975868728727583812481,984770902183611232881)
  n619 : Rel P buyer buyer (8782818558548254228165,8862938119652501095929)
  n622 : Rel P buyer buyer (148737803494525813,150094635296999121)
  n624 : Rel P buyer buyer (16526422610502869,16677181699666569)
  n630 : Rel P buyer buyer (1338640231450732226,1350851717672992089)
  n849 : Rel P buyer buyer (1338640231450732303,1350851717672992089)
  n870 : Rel P buyer buyer (975868728727583847586,984770902183611232881)
  n1203 : Rel P buyer buyer (148737803494525823,150094635296999121)
  n1533 : Rel P buyer buyer (446213410483577417,450283905890997363)
  n1538 : Rel P buyer buyer (446213410483577416,450283905890997363)
  n1547 : Rel P buyer buyer (4015920694352196737,4052555153018976267)
  n1552 : Rel P buyer buyer (108429858747509311415,109418989131512359209)

theorem purchasedNodes {P : ℕ → Prop} (inv : Inv P) (funds : Book) : PaidNodes P := by
  have n0 := ordinary inv buyer buyer (4015920694352196886,4052555153018976267) 30 (by decide +kernel)
  have n1 := ordinary inv buyer (upper buyer) (4015920694352196887,4052555153018976267) 30 (by decide +kernel)
  have e6 := purchased inv buyer (wallet .w82) (12063403087320059,12173449145352192)
    (36143286249169771976,36472996377170786403) (4015920694352196887,4052555153018976267) 63 (funds .w82) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n6 := chain n1 (flip e6)
  have e12 := purchased inv buyer (wallet .w71) (1787170827751119,1803473947459584)
    (4015920694352196887,4052555153018976267) (12047762083056590639,12157665459056928801) 70 (funds .w71) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n12 := chain n1 e12
  have e15 := purchased inv buyer (wallet .w18) (3268716648836,3298534883328)
    (148737803494525805,150094635296999121) (4015920694352196887,4052555153018976267) 72 (funds .w18) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n15 := chain n1 (flip e15)
  have e37 := purchased inv buyer (wallet .w22) (180746955814039183,182395784908505088)
    (12047762083056590636,12157665459056928801) (4015920694352196886,4052555153018976267) 76 (funds .w22) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n37 := chain n0 (flip e37)
  have e40 := purchased inv buyer (wallet .w991) (3347165848408132,3377699720527872)
    (4015920694352196886,4052555153018976267) (26348455675644763493681,26588814358957503287787) 82 (funds .w991) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n40 := chain n0 e40
  have e43 := purchased inv buyer (wallet .w9) (209197865525508,211106232532992)
    (4015920694352196886,4052555153018976267) (4015920694352196772,4052555153018976267) 73 (funds .w9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n43 := chain n0 e43
  have e53 := purchased inv buyer (wallet .w92) (2231443898938755,2251799813685248)
    (4015920694352196887,4052555153018976267) (36143286249169771204,36472996377170786403) 80 (funds .w92) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n53 := chain n1 e53
  have e54 := purchased inv buyer (wallet .w9) (5648342369188724,5699868278390784)
    (4015920694352196887,4052555153018976267) (12047762083056590258,12157665459056928801) 73 (funds .w9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n54 := chain n1 e54
  have e58 := purchased inv buyer (wallet .w57) (35703102383020085,36028797018963968)
    (4015920694352196887,4052555153018976267) (975868728727583842589,984770902183611232881) 81 (funds .w57) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n58 := chain n1 e58
  have e27 := purchased inv buyer (wallet .w91) (40713985419705199,41085390865563648)
    (12047762083056590639,12157665459056928801) (8782818558548254575257,8862938119652501095929) 59 (funds .w91) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n27 := chain n12 e27
  have e83 := purchased inv buyer (wallet .w54) (10041497545224398,10133099161583616)
    (148737803494525805,150094635296999121) (12047762083056590152,12157665459056928801) 77 (funds .w54) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n83 := chain n15 e83
  have e84 := purchased inv buyer (wallet .w0) (893585413875559,901736973729792)
    (12047762083056590164,12157665459056928801) (148737803494525805,150094635296999121) 62 (funds .w0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n84 := chain n15 (flip e84)
  have e86 := purchased inv buyer (wallet .w20) (40165990180897594,40532396646334464)
    (446213410483577414,450283905890997363) (148737803494525805,150094635296999121) 78 (funds .w20) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n86 := chain n15 (flip e86)
  have e111 := purchased inv buyer (wallet .w9) (17851551191510042,18014398509481984)
    (49579267831508603,50031545098999707) (4015920694352196772,4052555153018976267) 81 (funds .w9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n111 := chain n43 (flip e111)
  have e129 := purchased inv buyer (wallet .w244) (4021134362440019,4057816381784064)
    (12047762083056590258,12157665459056928801) (36143286249169770776,36472996377170786403) 65 (funds .w244) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n129 := chain n54 e129
  have e134 := purchased inv buyer (wallet .w4677) (3347165848408132,3377699720527872)
    (4015920694352196848,4052555153018976267) (26348455675644763493681,26588814358957503287787) 74 (funds .w4677) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n134 := chain n40 (flip e134)
  have e153 := purchased inv buyer (wallet .w487) (2757979672455,2783138807808)
    (446213410483577426,450283905890997363) (49579267831508603,50031545098999707) 71 (funds .w487) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n153 := chain n111 (flip e153)
  have e156 := purchased inv buyer (wallet .w228) (18616362789074,18786186952704)
    (49579267831508603,50031545098999707) (325289576242527940436,328256967394537077627) 68 (funds .w228) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n156 := chain n111 e156
  have e161 := purchased inv buyer (wallet .w83) (24126806174640117,24346898290704384)
    (49579267831508603,50031545098999707) (108429858747509313622,109418989131512359209) 63 (funds .w83) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n161 := chain n111 e161
  have e165 := purchased inv buyer (wallet .w57) (120497970542692786,121597189939003392)
    (49579267831508603,50031545098999707) (4015920694352196800,4052555153018976267) 78 (funds .w57) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n165 := chain n111 e165
  have e171 := purchased inv buyer (wallet .w458) (1673582924204066,1688849860263936)
    (2927606186182751462191,2954312706550833698643) (49579267831508603,50031545098999707) 82 (funds .w458) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n171 := chain n111 (flip e171)
  have e177 := purchased inv buyer (wallet .w120) (209197865525508,211106232532992)
    (49579267831508603,50031545098999707) (148737803494525807,150094635296999121) 78 (funds .w120) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n177 := chain n111 e177
  have e178 := purchased inv buyer (wallet .w48) (60248985271346392,60798594969501696)
    (49579267831508603,50031545098999707) (1338640231450732255,1350851717672992089) 78 (funds .w48) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n178 := chain n111 e178
  have e180 := purchased inv buyer (wallet .w9) (80331980361795190,81064793292668928)
    (12047762083056590279,12157665459056928801) (49579267831508603,50031545098999707) 80 (funds .w9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n180 := chain n111 (flip e180)
  have e185 := purchased inv buyer (wallet .w18) (2382894437001493,2404631929946112)
    (108429858747509312287,109418989131512359209) (49579267831508603,50031545098999707) 72 (funds .w18) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n185 := chain n111 (flip e185)
  have e187 := purchased inv buyer (wallet .w82) (7531123158918299,7599824371187712)
    (325289576242527936047,328256967394537077627) (49579267831508603,50031545098999707) 75 (funds .w82) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n187 := chain n111 (flip e187)
  have e189 := purchased inv buyer (wallet .w57) (80331980361795189,81064793292668928)
    (36143286249169770554,36472996377170786403) (49579267831508603,50031545098999707) 79 (funds .w57) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n189 := chain n111 (flip e189)
  have e265 := purchased inv buyer (wallet .w57) (203340325290794073,205195258022068224)
    (36143286249169770515,36472996377170786403) (446213410483577414,450283905890997363) 74 (funds .w57) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n265 := chain n86 (flip e265)
  have e268 := purchased inv buyer (wallet .w82) (22593369476754897,22799473113563136)
    (446213410483577414,450283905890997363) (26348455675644762684431,26588814358957503287787) 75 (funds .w82) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n268 := chain n86 e268
  have e270 := purchased inv buyer (wallet .w83) (240995941085385568,243194379878006784)
    (446213410483577414,450283905890997363) (975868728727583803063,984770902183611232881) 79 (funds .w83) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n270 := chain n86 e270
  have e297 := purchased inv buyer (wallet .w9) (120497970542692784,121597189939003392)
    (12047762083056590164,12157665459056928801) (325289576242527934373,328256967394537077627) 79 (funds .w9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n297 := chain n84 e297
  have e299 := purchased inv buyer (wallet .w82) (8925775595755021,9007199254740992)
    (12047762083056590164,12157665459056928801) (4015920694352196721,4052555153018976267) 80 (funds .w82) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n299 := chain n84 e299
  have e301 := purchased inv buyer (wallet .w5792) (39224599786032,39582418599936)
    (36143286249169770479,36472996377170786403) (12047762083056590164,12157665459056928801) 78 (funds .w5792) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n301 := chain n84 (flip e301)
  have e219 := purchased inv buyer (wallet .w48) (39224599786032,39582418599936)
    (446213410483577422,450283905890997363) (148737803494525807,150094635296999121) 69 (funds .w48) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n219 := chain n177 (flip e219)
  have e232 := purchased inv buyer (wallet .w398) (595723609250373,601157982486528)
    (4015920694352196779,4052555153018976267) (148737803494525807,150094635296999121) 66 (funds .w398) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n232 := chain n177 (flip e232)
  have e240 := purchased inv buyer (wallet .w86) (107109307149060255,108086391056891904)
    (148737803494525811,150094635296999121) (446213410483577426,450283905890997363) 82 (funds .w86) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n240 := chain n153 (flip e240)
  have e275 := purchased inv buyer (wallet .w34) (12882159449203597,12999674453557248)
    (1338640231450732255,1350851717672992089) (325289576242527937807,328256967394537077627) 54 (funds .w34) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n275 := chain n178 e275
  have e280 := purchased inv buyer (wallet .w27) (7531123158918299,7599824371187712)
    (4015920694352196763,4052555153018976267) (1338640231450732255,1350851717672992089) 77 (funds .w27) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n280 := chain n178 (flip e280)
  have e308 := purchased inv buyer (wallet .w94) (254749735201535,257073640316928)
    (12047762083056590279,12157665459056928801) (237136101080802866432876,239299329230617529590083) 46 (funds .w94) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n308 := chain n180 e308
  have e321 := purchased inv buyer (wallet .w83) (71406204766040168,72057594037927936)
    (36143286249169770554,36472996377170786403) (2927606186182751414417,2954312706550833698643) 82 (funds .w83) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n321 := chain n189 e321
  have e331 := purchased inv buyer (wallet .w4777) (18616362789072,18786186952704)
    (108429858747509313479,109418989131512359209) (325289576242527940436,328256967394537077627) 67 (funds .w4777) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n331 := chain n156 (flip e331)
  have e332 := purchased inv buyer (wallet .w87) (1673582924204066,1688849860263936)
    (1338640231450732271,1350851717672992089) (2927606186182751462191,2954312706550833698643) 76 (funds .w87) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n332 := chain n171 (flip e332)
  have e341 := purchased inv buyer (wallet .w14) (3765561579459149,3799912185593856)
    (148737803494525811,150094635296999121) (36143286249169772066,36472996377170786403) 75 (funds .w14) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n341 := chain n240 e341
  have e342 := purchased inv buyer (wallet .w22) (305010487936191123,307792887033102336)
    (148737803494525811,150094635296999121) (36143286249169772057,36472996377170786403) 72 (funds .w22) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n342 := chain n240 e342
  have e353 := purchased inv buyer (wallet .w83) (53554653574530126,54043195528445952)
    (148737803494525811,150094635296999121) (12047762083056590218,12157665459056928801) 80 (funds .w83) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n353 := chain n240 e353
  have e361 := purchased inv buyer (wallet .w34) (2231443898938754,2251799813685248)
    (148737803494525811,150094635296999121) (446213410483577326,450283905890997363) 80 (funds .w34) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n361 := chain n240 e361
  have e370 := purchased inv buyer (wallet .w9) (114378932976071670,115422332637413376)
    (148737803494525811,150094635296999121) (4015920694352196863,4052555153018976267) 71 (funds .w9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n370 := chain n240 e370
  have e404 := purchased inv buyer (wallet .w123) (278930487367344,281474976710656)
    (446213410483577422,450283905890997363) (148737803494525808,150094635296999121) 83 (funds .w123) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n404 := chain n219 e404
  have e418 := purchased inv buyer (wallet .w22) (428437228596241019,432345564227567616)
    (1338640231450732271,1350851717672992089) (975868728727583822848,984770902183611232881) 82 (funds .w22) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n418 := chain n332 e418
  have e441 := purchased inv buyer (wallet .w3995) (18616362789074,18786186952704)
    (108429858747509313479,109418989131512359209) (12047762083056590393,12157665459056928801) 63 (funds .w3995) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n441 := chain n331 e441
  have e450 := purchased inv buyer (wallet .w7596) (254749735201534,257073640316928)
    (237136101080802866432876,239299329230617529590083) (26348455675644762936986,26588814358957503287787) 43 (funds .w7596) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n450 := chain n308 e450
  have e468 := purchased inv buyer (wallet .w174) (1673582924204066,1688849860263936)
    (148737803494525808,150094635296999121) (108429858747509311459,109418989131512359209) 71 (funds .w174) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n468 := chain n404 e468
  have e474 := purchased inv buyer (wallet .w9) (8925775595755019,9007199254740992)
    (446213410483577326,450283905890997363) (4015920694352195933,4052555153018976267) 80 (funds .w9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n474 := chain n361 e474
  have e524 := purchased inv buyer (wallet .w7257) (6981136045902,7044820107264)
    (12047762083056590218,12157665459056928801) (36143286249169770653,36472996377170786403) 71 (funds .w7257) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n524 := chain n353 e524
  have e541 := purchased inv buyer (wallet .w1344) (836791462102033,844424930131968)
    (2927606186182751537230,2954312706550833698643) (36143286249169772066,36472996377170786403) 78 (funds .w1344) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n541 := chain n341 (flip e541)
  have e544 := purchased inv buyer (wallet .w463) (335094530203334,338151365148672)
    (975868728727583845687,984770902183611232881) (36143286249169772066,36472996377170786403) 60 (funds .w463) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n544 := chain n341 (flip e544)
  have e558 := purchased inv buyer (wallet .w1236) (254749735201535,257073640316928)
    (26348455675644762936986,26588814358957503287787) (975868728727583812481,984770902183611232881) 38 (funds .w1236) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n558 := chain n450 e558
  have e588 := purchased inv buyer (wallet .w499) (1255187193153049,1266637395197952)
    (4015920694352195933,4052555153018976267) (612089726314921,617673396283947) 77 (funds .w499) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n588 := chain n474 e588
  have e619 := purchased inv buyer (wallet .w11083) (1673582924204066,1688849860263936)
    (108429858747509311459,109418989131512359209) (8782818558548254228165,8862938119652501095929) 82 (funds .w11083) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n619 := chain n468 e619
  have e622 := purchased inv buyer (wallet .w32) (335094530203334,338151365148672)
    (148737803494525813,150094635296999121) (975868728727583845687,984770902183611232881) 66 (funds .w32) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n622 := chain n544 (flip e622)
  have e624 := purchased inv buyer (wallet .w219) (836791462102033,844424930131968)
    (16526422610502869,16677181699666569) (2927606186182751537230,2954312706550833698643) 79 (funds .w219) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n624 := chain n541 (flip e624)
  have e630 := purchased inv buyer (wallet .w1516) (156898399144131,158329674399744)
    (612089726314921,617673396283947) (1338640231450732226,1350851717672992089) 76 (funds .w1516) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n630 := chain n588 e630
  have e813 := purchased inv buyer (wallet .w32) (1255187193153049,1266637395197952)
    (16526422610502869,16677181699666569) (79045367026934296749284,79766443076872509863361) 79 (funds .w32) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n813 := chain n624 e813
  have e849 := purchased inv buyer (wallet .w9) (20082995090448798,20266198323167232)
    (16526422610502869,16677181699666569) (1338640231450732303,1350851717672992089) 78 (funds .w9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n849 := chain n624 e849
  have e870 := purchased inv buyer (wallet .w219) (2824171184594362,2849934139195392)
    (16526422610502869,16677181699666569) (975868728727583847586,984770902183611232881) 76 (funds .w219) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n870 := chain n624 e870
  have e1034 := purchased inv buyer (wallet .w9) (53554653574530125,54043195528445952)
    (49579267831508602,50031545098999707) (1338640231450732226,1350851717672992089) 81 (funds .w9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n1034 := chain n630 (flip e1034)
  have e1203 := purchased inv buyer (wallet .w463) (1255187193153049,1266637395197952)
    (79045367026934296749284,79766443076872509863361) (148737803494525823,150094635296999121) 73 (funds .w463) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n1203 := chain n813 e1203
  have e1533 := purchased inv buyer (wallet .w582) (470695197432393,474989023199232)
    (49579267831508602,50031545098999707) (446213410483577417,450283905890997363) 78 (funds .w582) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n1533 := chain n1034 e1533
  have e1538 := purchased inv buyer (wallet .w32) (223396353468889,225434243432448)
    (49579267831508602,50031545098999707) (446213410483577416,450283905890997363) 67 (funds .w32) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n1538 := chain n1034 e1538
  have e1547 := purchased inv buyer (wallet .w2869) (29418449839524,29686813949952)
    (49579267831508602,50031545098999707) (4015920694352196737,4052555153018976267) 73 (funds .w2869) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n1547 := chain n1034 e1547
  have e1552 := purchased inv buyer (wallet .w9) (114378932976071666,115422332637413376)
    (49579267831508602,50031545098999707) (108429858747509311415,109418989131512359209) 71 (funds .w9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n1552 := chain n1034 e1552
  exact {
    n0 := n0
    n1 := n1
    n6 := n6
    n12 := n12
    n15 := n15
    n27 := n27
    n37 := n37
    n53 := n53
    n54 := n54
    n58 := n58
    n83 := n83
    n86 := n86
    n111 := n111
    n129 := n129
    n134 := n134
    n153 := n153
    n161 := n161
    n165 := n165
    n177 := n177
    n180 := n180
    n185 := n185
    n187 := n187
    n189 := n189
    n219 := n219
    n232 := n232
    n240 := n240
    n265 := n265
    n268 := n268
    n270 := n270
    n275 := n275
    n280 := n280
    n297 := n297
    n299 := n299
    n301 := n301
    n321 := n321
    n342 := n342
    n353 := n353
    n370 := n370
    n418 := n418
    n441 := n441
    n468 := n468
    n524 := n524
    n558 := n558
    n619 := n619
    n622 := n622
    n624 := n624
    n630 := n630
    n849 := n849
    n870 := n870
    n1203 := n1203
    n1533 := n1533
    n1538 := n1538
    n1547 := n1547
    n1552 := n1552
  }

theorem assemble {P : ℕ → Prop} (inv : Inv P) (nodes : PaidNodes P) :
    Rel P buyer buyer (upper buyer) := by
  have c0_2 := closeLeaf inv nodes.n1538 nodes.n15 0 2 1 (223106705241788708,450283905890997363)
    (by decide +kernel) (by decide +kernel)
  have c1_4 := closeLeaf inv nodes.n1533 nodes.n15 1 4 2 (224124329093643695,450283905890997363)
    (by decide +kernel) (by decide +kernel)
  have c3_64 := closeLeaf inv nodes.n111 nodes.n15 3 64 6 (28079142627446399,450283905890997363)
    (by decide +kernel) (by decide +kernel)
  have c35_128 := closeLeaf inv nodes.n161 nodes.n53 35 128 7 (276897268009015445105,984770902183611232881)
    (by decide +kernel) (by decide +kernel)
  have c99_1024 := closeLeaf inv nodes.n189 nodes.n299 99 1024 10 (96160339887602632676,984770902183611232881)
    (by decide +kernel) (by decide +kernel)
  have c611_2048 := closeLeaf inv nodes.n418 nodes.n53 611 2048 11 (7945368178222011363308,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)
  have c1635_8192 := closeLeaf inv nodes.n870 nodes.n1 1635 8192 13 (1769981279808396917294,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)
  have c5731_8192 := closeLeaf inv nodes.n619 nodes.n270 5731 8192 13 (167439159170135481560660,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)
  have c3683_32768 := closeLeaf inv nodes.n624 nodes.n15 3683 32768 15 (455614518715308893,4052555153018976267)
    (by decide +kernel) (by decide +kernel)
  have c20067_32768 := closeLeaf inv nodes.n524 nodes.n86 20067 32768 15 (16283694036769893287318,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)
  have c11875_16384 := closeLeaf inv nodes.n187 nodes.n299 11875 16384 14 (2141442321562337214527,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)
  have c7779_8192 := closeLeaf inv nodes.n0 nodes.n6 7779 8192 13 (8417184869547772739237,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)
  have c355_4096 := closeLeaf inv nodes.n558 nodes.n54 355 4096 12 (770294397225387242033,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)
  have c2403_16384 := closeLeaf inv nodes.n275 nodes.n299 2403 16384 14 (433480288087636482500,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)
  have c10595_16384 := closeLeaf inv nodes.n321 nodes.n265 10595 16384 14 (17195729772267479986379,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)
  have c6499_8192 := closeLeaf inv nodes.n0 nodes.n1 6499 8192 13 (781372309816896604778,984770902183611232881)
    (by decide +kernel) (by decide +kernel)
  have c1379_2048 := closeLeaf inv nodes.n630 nodes.n299 1379 2048 11 (73729109312062037432,109418989131512359209)
    (by decide +kernel) (by decide +kernel)
  have c867_2048 := closeLeaf inv nodes.n153 nodes.n1 867 2048 11 (46374362029183947632,109418989131512359209)
    (by decide +kernel) (by decide +kernel)
  have c1891_4096 := closeLeaf inv nodes.n1552 nodes.n83 1891 4096 12 (4093896192095075152985,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)
  have c3939_4096 := closeLeaf inv nodes.n275 nodes.n54 3939 4096 12 (947262805769036188997,984770902183611232881)
    (by decide +kernel) (by decide +kernel)
  have c227_256 := closeLeaf inv nodes.n342 nodes.n1 227 256 8 (292342270214072049101,328256967394537077627)
    (by decide +kernel) (by decide +kernel)
  have c19_1024 := closeLeaf inv nodes.n849 nodes.n15 19 1024 10 (237347075981580311,12157665459056928801)
    (by decide +kernel) (by decide +kernel)
  have c531_1024 := closeLeaf inv nodes.n111 nodes.n15 531 1024 10 (18948539416530134135,36472996377170786403)
    (by decide +kernel) (by decide +kernel)
  have c275_512 := closeLeaf inv nodes.n468 nodes.n297 275 512 9 (4777521096607394639861,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)
  have c147_1024 := closeLeaf inv nodes.n619 nodes.n268 147 1024 10 (11528039550124212146453,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)
  have c659_16384 := closeLeaf inv nodes.n134 nodes.n12 659 16384 14 (39669182938704064106,984770902183611232881)
    (by decide +kernel) (by decide +kernel)
  have c8851_65536 := closeLeaf inv nodes.n134 nodes.n1 8851 65536 16 (133013658507627420137,984770902183611232881)
    (by decide +kernel) (by decide +kernel)
  have c41619_65536 := closeLeaf inv nodes.n180 nodes.n301 41619 65536 16 (1876197328798299109730,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)
  have c25235_32768 := closeLeaf inv nodes.n185 nodes.n129 25235 32768 15 (184294302650015690981198,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)
  have c4755_16384 := closeLeaf inv nodes.n185 nodes.n129 4755 16384 14 (23154814587253156658264,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)
  have c12947_16384 := closeLeaf inv nodes.n134 nodes.n58 12947 16384 14 (2334742078729237466300,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)
  have c2707_4096 := closeLeaf inv nodes.n1203 nodes.n15 2707 4096 12 (24113414179504513811,36472996377170786403)
    (by decide +kernel) (by decide +kernel)
  have c1683_4096 := closeLeaf inv nodes.n185 nodes.n129 1683 4096 12 (3643825115706471581726,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)
  have c3731_4096 := closeLeaf inv nodes.n468 nodes.n297 3731 4096 12 (218032942739383497501164,239299329230617529590083)
    (by decide +kernel) (by decide +kernel)
  have c403_512 := closeLeaf inv nodes.n111 nodes.n15 403 512 9 (9592943246255857223,12157665459056928801)
    (by decide +kernel) (by decide +kernel)
  have c83_128 := closeLeaf inv nodes.n619 nodes.n297 83 128 7 (5815677206950826915549,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)
  have c51_128 := closeLeaf inv nodes.n111 nodes.n15 51 128 7 (548688108068541632,1350851717672992089)
    (by decide +kernel) (by decide +kernel)
  have c115_256 := closeLeaf inv nodes.n619 nodes.n297 115 256 8 (12047117605295928284297,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)
  have c243_256 := closeLeaf inv nodes.n1203 nodes.n15 243 256 8 (1287482842289014883,1350851717672992089)
    (by decide +kernel) (by decide +kernel)
  have c11_16 := closeLeaf inv nodes.n177 nodes.n15 11 16 4 (337458523455284276,450283905890997363)
    (by decide +kernel) (by decide +kernel)
  have c7_32 := closeLeaf inv nodes.n177 nodes.n15 7 32 5 (337331320473802403,1350851717672992089)
    (by decide +kernel) (by decide +kernel)
  have c23_1024 := closeLeaf inv nodes.n1203 nodes.n15 23 1024 10 (94945985560340480,4052555153018976267)
    (by decide +kernel) (by decide +kernel)
  have c535_4096 := closeLeaf inv nodes.n524 nodes.n86 535 4096 12 (1159778982561678794090,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)
  have c2583_4096 := closeLeaf inv nodes.n468 nodes.n297 2583 4096 12 (50321232381491364078398,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)
  have c1559_2048 := closeLeaf inv nodes.n849 nodes.n1 1559 2048 11 (250038037961096597642,328256967394537077627)
    (by decide +kernel) (by decide +kernel)
  have c279_512 := closeLeaf inv nodes.n37 nodes.n12 279 512 9 (538529200074131089484,984770902183611232881)
    (by decide +kernel) (by decide +kernel)
  have c151_256 := closeLeaf inv nodes.n240 nodes.n15 151 256 8 (2406061518750850052,4052555153018976267)
    (by decide +kernel) (by decide +kernel)
  have c87_256 := closeLeaf inv nodes.n37 nodes.n12 87 256 8 (112826741170184584769,328256967394537077627)
    (by decide +kernel) (by decide +kernel)
  have c215_512 := closeLeaf inv nodes.n353 nodes.n86 215 512 9 (138477612433726561769,328256967394537077627)
    (by decide +kernel) (by decide +kernel)
  have c471_512 := closeLeaf inv nodes.n219 nodes.n1 471 512 9 (11207633190036855578,12157665459056928801)
    (by decide +kernel) (by decide +kernel)
  have c55_256 := closeLeaf inv nodes.n524 nodes.n86 55 256 8 (71794620245867450021,328256967394537077627)
    (by decide +kernel) (by decide +kernel)
  have c183_512 := closeLeaf inv nodes.n619 nodes.n297 183 512 9 (28664657129091022642673,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)
  have c439_512 := closeLeaf inv nodes.n177 nodes.n12 439 512 9 (94030011889612177751,109418989131512359209)
    (by decide +kernel) (by decide +kernel)
  have c119_128 := closeLeaf inv nodes.n240 nodes.n15 119 128 7 (1266328083082318679,1350851717672992089)
    (by decide +kernel) (by decide +kernel)
  have c15_64 := closeLeaf inv nodes.n177 nodes.n15 15 64 6 (1012566374838075638,4052555153018976267)
    (by decide +kernel) (by decide +kernel)
  have c47_128 := closeLeaf inv nodes.n441 nodes.n53 47 128 7 (123073180029576332729,328256967394537077627)
    (by decide +kernel) (by decide +kernel)
  have c111_256 := closeLeaf inv nodes.n0 nodes.n6 111 256 8 (430802495590267307396,984770902183611232881)
    (by decide +kernel) (by decide +kernel)
  have c239_1024 := closeLeaf inv nodes.n280 nodes.n86 239 1024 10 (25644109630057581215,109418989131512359209)
    (by decide +kernel) (by decide +kernel)
  have c751_2048 := closeLeaf inv nodes.n165 nodes.n86 751 2048 11 (40176802097906880410,109418989131512359209)
    (by decide +kernel) (by decide +kernel)
  have c1775_2048 := closeLeaf inv nodes.n468 nodes.n301 1775 2048 11 (2561930009918902620362,2954312706550833698643)
    (by decide +kernel) (by decide +kernel)
  have c495_1024 := closeLeaf inv nodes.n622 nodes.n15 495 1024 10 (1962920626405024853,4052555153018976267)
    (by decide +kernel) (by decide +kernel)
  have c1007_4096 := closeLeaf inv nodes.n111 nodes.n15 1007 4096 12 (997299550728628247,4052555153018976267)
    (by decide +kernel) (by decide +kernel)
  have c3055_4096 := closeLeaf inv nodes.n134 nodes.n1 3055 4096 12 (244909747306287426782,328256967394537077627)
    (by decide +kernel) (by decide +kernel)
  have c2031_4096 := closeLeaf inv nodes.n1547 nodes.n86 2031 4096 12 (162845505457653157373,328256967394537077627)
    (by decide +kernel) (by decide +kernel)
  have c4079_4096 := closeLeaf inv nodes.n280 nodes.n86 4079 4096 12 (980921967464765088560,984770902183611232881)
    (by decide +kernel) (by decide +kernel)
  have c31_256 := closeLeaf inv nodes.n177 nodes.n15 31 256 8 (4557836616958844336,36472996377170786403)
    (by decide +kernel) (by decide +kernel)
  have c159_256 := closeLeaf inv nodes.n232 nodes.n15 159 256 8 (7598111601848079179,12157665459056928801)
    (by decide +kernel) (by decide +kernel)
  have c95_1024 := closeLeaf inv nodes.n177 nodes.n15 95 1024 10 (30771192850315967108,328256967394537077627)
    (by decide +kernel) (by decide +kernel)
  have c607_1024 := closeLeaf inv nodes.n37 nodes.n27 607 1024 10 (5262291266784781659965,8862938119652501095929)
    (by decide +kernel) (by decide +kernel)
  have c351_4096 := closeLeaf inv nodes.n165 nodes.n15 351 4096 12 (84626576024212677386,984770902183611232881)
    (by decide +kernel) (by decide +kernel)
  have c2399_4096 := closeLeaf inv nodes.n37 nodes.n27 2399 4096 12 (46737974196397481800142,79766443076872509863361)
    (by decide +kernel) (by decide +kernel)
  have c1375_2048 := closeLeaf inv nodes.n370 nodes.n1 1375 2048 11 (220546201046743657073,328256967394537077627)
    (by decide +kernel) (by decide +kernel)
  have c863_2048 := closeLeaf inv nodes.n37 nodes.n27 863 2048 11 (11217038695046860400921,26588814358957503287787)
    (by decide +kernel) (by decide +kernel)
  have c1887_2048 := closeLeaf inv nodes.n177 nodes.n15 1887 2048 11 (907831328686133779433,984770902183611232881)
    (by decide +kernel) (by decide +kernel)
  have c223_512 := closeLeaf inv nodes.n165 nodes.n15 223 512 9 (15956291949918467069,36472996377170786403)
    (by decide +kernel) (by decide +kernel)
  have c479_512 := closeLeaf inv nodes.n177 nodes.n15 479 512 9 (102578370415511580812,109418989131512359209)
    (by decide +kernel) (by decide +kernel)
  have c63_128 := closeLeaf inv nodes.n1538 nodes.n15 63 128 7 (2025991369801153919,4052555153018976267)
    (by decide +kernel) (by decide +kernel)
  have c127_128 := closeLeaf inv nodes.n177 nodes.n15 127 128 7 (12156806838931926158,12157665459056928801)
    (by decide +kernel) (by decide +kernel)
  have c1635_4096 := halves 1635 4096 c1635_8192 c5731_8192
  have c3683_16384 := halves 3683 16384 c3683_32768 c20067_32768
  have c3683_8192 := halves 3683 8192 c3683_16384 c11875_16384
  have c3683_4096 := halves 3683 4096 c3683_8192 c7779_8192
  have c1635_2048 := halves 1635 2048 c1635_4096 c3683_4096
  have c611_1024 := halves 611 1024 c611_2048 c1635_2048
  have c99_512 := halves 99 512 c99_1024 c611_1024
  have c2403_8192 := halves 2403 8192 c2403_16384 c10595_16384
  have c2403_4096 := halves 2403 4096 c2403_8192 c6499_8192
  have c355_2048 := halves 355 2048 c355_4096 c2403_4096
  have c355_1024 := halves 355 1024 c355_2048 c1379_2048
  have c1891_2048 := halves 1891 2048 c1891_4096 c3939_4096
  have c867_1024 := halves 867 1024 c867_2048 c1891_2048
  have c355_512 := halves 355 512 c355_1024 c867_1024
  have c99_256 := halves 99 256 c99_512 c355_512
  have c99_128 := halves 99 128 c99_256 c227_256
  have c35_64 := halves 35 64 c35_128 c99_128
  have c3_32 := halves 3 32 c3_64 c35_64
  have c19_512 := halves 19 512 c19_1024 c531_1024
  have c19_256 := halves 19 256 c19_512 c275_512
  have c8851_32768 := halves 8851 32768 c8851_65536 c41619_65536
  have c8851_16384 := halves 8851 16384 c8851_32768 c25235_32768
  have c659_8192 := halves 659 8192 c659_16384 c8851_16384
  have c4755_8192 := halves 4755 8192 c4755_16384 c12947_16384
  have c659_4096 := halves 659 4096 c659_8192 c4755_8192
  have c659_2048 := halves 659 2048 c659_4096 c2707_4096
  have c1683_2048 := halves 1683 2048 c1683_4096 c3731_4096
  have c659_1024 := halves 659 1024 c659_2048 c1683_2048
  have c147_512 := halves 147 512 c147_1024 c659_1024
  have c147_256 := halves 147 256 c147_512 c403_512
  have c19_128 := halves 19 128 c19_256 c147_256
  have c19_64 := halves 19 64 c19_128 c83_128
  have c115_128 := halves 115 128 c115_256 c243_256
  have c51_64 := halves 51 64 c51_128 c115_128
  have c19_32 := halves 19 32 c19_64 c51_64
  have c3_16 := halves 3 16 c3_32 c19_32
  have c3_8 := halves 3 8 c3_16 c11_16
  have c535_2048 := halves 535 2048 c535_4096 c2583_4096
  have c535_1024 := halves 535 1024 c535_2048 c1559_2048
  have c23_512 := halves 23 512 c23_1024 c535_1024
  have c23_256 := halves 23 256 c23_512 c279_512
  have c23_128 := halves 23 128 c23_256 c151_256
  have c215_256 := halves 215 256 c215_512 c471_512
  have c87_128 := halves 87 128 c87_256 c215_256
  have c23_64 := halves 23 64 c23_128 c87_128
  have c183_256 := halves 183 256 c183_512 c439_512
  have c55_128 := halves 55 128 c55_256 c183_256
  have c55_64 := halves 55 64 c55_128 c119_128
  have c23_32 := halves 23 32 c23_64 c55_64
  have c7_16 := halves 7 16 c7_32 c23_32
  have c751_1024 := halves 751 1024 c751_2048 c1775_2048
  have c239_512 := halves 239 512 c239_1024 c751_1024
  have c1007_2048 := halves 1007 2048 c1007_4096 c3055_4096
  have c2031_2048 := halves 2031 2048 c2031_4096 c4079_4096
  have c1007_1024 := halves 1007 1024 c1007_2048 c2031_2048
  have c495_512 := halves 495 512 c495_1024 c1007_1024
  have c239_256 := halves 239 256 c239_512 c495_512
  have c111_128 := halves 111 128 c111_256 c239_256
  have c47_64 := halves 47 64 c47_128 c111_128
  have c15_32 := halves 15 32 c15_64 c47_64
  have c31_128 := halves 31 128 c31_256 c159_256
  have c95_512 := halves 95 512 c95_1024 c607_1024
  have c351_2048 := halves 351 2048 c351_4096 c2399_4096
  have c351_1024 := halves 351 1024 c351_2048 c1375_2048
  have c863_1024 := halves 863 1024 c863_2048 c1887_2048
  have c351_512 := halves 351 512 c351_1024 c863_1024
  have c95_256 := halves 95 256 c95_512 c351_512
  have c223_256 := halves 223 256 c223_512 c479_512
  have c95_128 := halves 95 128 c95_256 c223_256
  have c31_64 := halves 31 64 c31_128 c95_128
  have c63_64 := halves 63 64 c63_128 c127_128
  have c31_32 := halves 31 32 c31_64 c63_64
  have c15_16 := halves 15 16 c15_32 c31_32
  have c7_8 := halves 7 8 c7_16 c15_16
  have c3_4 := halves 3 4 c3_8 c7_8
  have c1_2 := halves 1 2 c1_4 c3_4
  have c0_1 := halves 0 1 c0_2 c1_2
  intro u room
  have f := c0_1 u
  simp only [Nat.one_mul,Nat.zero_add] at f
  exact f room

theorem all_funded {P : ℕ → Prop} (inv : Inv P) (funds : Book) :
    Rel P buyer buyer (upper buyer) := assemble inv (purchasedNodes inv funds)

#print axioms purchasedNodes
#print axioms assemble
#print axioms all_funded
end CollatzConjecture.Row314B02OddCover
