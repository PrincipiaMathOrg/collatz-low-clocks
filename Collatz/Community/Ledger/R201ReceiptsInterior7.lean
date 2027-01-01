-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R201ReceiptsInteriorCore

namespace CollatzConjecture.R201ReceiptsInterior7
open CollatzConjecture.R201ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_1261 (z : Nat) :
    Floor LowDonors (3223914614683024469623858 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174900) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1262 (z : Nat) :
    Floor LowDonors (151120997563266846254386 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940586) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1263 (z : Nat) :
    Floor LowDonors (363099926152073081332018 + 919064635994651045658624 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 118751397071410) (alpha := 300578991243264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1264 (z : Nat) :
    Floor LowDonors (4080266934208206761398834 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516697947) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1265 (z : Nat) :
    Floor LowDonors (8395610975737041662002 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1737560450974) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1266 (z : Nat) :
    Floor LowDonors (151120997563266749914930 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1737560450974) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1267 (z : Nat) :
    Floor LowDonors (2040133467104103766413106 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6755635033395897) (alpha := 17099604835172352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1269 (z : Nat) :
    Floor LowDonors (12593416463699424350770 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10425362705934) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1270 (z : Nat) :
    Floor LowDonors (2040133467119431063474738 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1688908758361662) (alpha := 4274901208793088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1271 (z : Nat) :
    Floor LowDonors (1180632793471639130674 + 2988372539940947361792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 977377753680) (alpha := 2473901162496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1272 (z : Nat) :
    Floor LowDonors (2149276409804877565468978 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431658) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1273 (z : Nat) :
    Floor LowDonors (402989326838403869479474 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606589955) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1274 (z : Nat) :
    Floor LowDonors (56670374086651996312114 + 143441881917165473366016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46914132176712) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1275 (z : Nat) :
    Floor LowDonors (3626903941545753551082034 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459309704) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1276 (z : Nat) :
    Floor LowDonors (14167593521663469774130 + 35860470479291368341504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23457066088355) (alpha := 59373627899904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1277 (z : Nat) :
    Floor LowDonors (302241995126100789596722 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940229) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1278 (z : Nat) :
    Floor LowDonors (1813451970756579364587826 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724644) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1279 (z : Nat) :
    Floor LowDonors (100747331708699353991986 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646740) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1280 (z : Nat) :
    Floor LowDonors (604483990252196155771186 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819760910) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1281 (z : Nat) :
    Floor LowDonors (1360088978067435841376050 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4503756688924085) (alpha := 11399736556781568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1282 (z : Nat) :
    Floor LowDonors (805978653702493021272370 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10425362706266) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1283 (z : Nat) :
    Floor LowDonors (1813451970830602516646194 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5864266522273) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1284 (z : Nat) :
    Floor LowDonors (393544264503275015986 + 996124179980315787264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1303170338282) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1285 (z : Nat) :
    Floor LowDonors (3223914614809956814072114 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10425362706266) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1287 (z : Nat) :
    Floor LowDonors (1360088978069497586160178 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172232726) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1288 (z : Nat) :
    Floor LowDonors (170011122258687189357106 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 140742396529090) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1291 (z : Nat) :
    Floor LowDonors (2417935961108663312880178 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639604507) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1297 (z : Nat) :
    Floor LowDonors (906725985378300416791090 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114820688) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1298 (z : Nat) :
    Floor LowDonors (1611957307341872783840050 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431252) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1299 (z : Nat) :
    Floor LowDonors (3626903941519218962805298 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229643867) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1300 (z : Nat) :
    Floor LowDonors (1813451970759609488806450 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229643868) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1301 (z : Nat) :
    Floor LowDonors (15938542712377709775154 + 40343029289202789384192 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 51541404978) (alpha := 130459631616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1303 (z : Nat) :
    Floor LowDonors (110684324391511953970 + 280159925619463815168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 91629164409) (alpha := 231928233984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1304 (z : Nat) :
    Floor LowDonors (805978653702464305064242 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450825071) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1305 (z : Nat) :
    Floor LowDonors (537319102468295505364786 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483608355) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1307 (z : Nat) :
    Floor LowDonors (1611957307405393811261746 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803300335) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1309 (z : Nat) :
    Floor LowDonors (2417935961008796464878130 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639521833) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1310 (z : Nat) :
    Floor LowDonors (604483990252199395234354 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409880457) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1311 (z : Nat) :
    Floor LowDonors (340022244516862597657138 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 70371198264438) (alpha := 178120883699712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1312 (z : Nat) :
    Floor LowDonors (37780249390762402662706 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235055) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1313 (z : Nat) :
    Floor LowDonors (18890124695381195133490 + 47813960639055157788672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15638044058763) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1314 (z : Nat) :
    Floor LowDonors (805978653669598386585394 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2606340676458) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1316 (z : Nat) :
    Floor LowDonors (1020066733550584843077682 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516693090) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1317 (z : Nat) :
    Floor LowDonors (33582443902899913640242 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431160) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1319 (z : Nat) :
    Floor LowDonors (21251390282303880448306 + 53790705718937052512256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 35185599132217) (alpha := 89060441849856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1321 (z : Nat) :
    Floor LowDonors (33582443902926557319730 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215602) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1322 (z : Nat) :
    Floor LowDonors (604483990252677183923506 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819761706) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1323 (z : Nat) :
    Floor LowDonors (1120678784419253490226 + 2836619246897071128576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 927745289618) (alpha := 2348273369088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1325 (z : Nat) :
    Floor LowDonors (16791221951463245105458 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215601) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1326 (z : Nat) :
    Floor LowDonors (3541898380386783856690 + 8965117619822842085376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044081) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1327 (z : Nat) :
    Floor LowDonors (1530100100327092408723762 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4947974877970) (alpha := 12524124635136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1328 (z : Nat) :
    Floor LowDonors (100747331708779614325042 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293616) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1330 (z : Nat) :
    Floor LowDonors (2040133467102785384318002 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189586968) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1332 (z : Nat) :
    Floor LowDonors (50373665854389758497330 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823402) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1333 (z : Nat) :
    Floor LowDonors (113340748173313979844658 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 375313057413742) (alpha := 949978046398464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1335 (z : Nat) :
    Floor LowDonors (1494238379238033032242 + 3782158995862761504768 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 309248429873) (alpha := 782757789696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1336 (z : Nat) :
    Floor LowDonors (560339392214264739634 + 1418309623448535564288 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 927745289625) (alpha := 2348273369088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1338 (z : Nat) :
    Floor LowDonors (8965430275717435527730 + 22692953975176569028608 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7421962317258) (alpha := 18786186952704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1339 (z : Nat) :
    Floor LowDonors (50373665854446428692786 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1303170338230) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1343 (z : Nat) :
    Floor LowDonors (16791221951475393270322 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607810) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1345 (z : Nat) :
    Floor LowDonors (23907814067628164325682 + 60514543933804184076288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_9394)
    .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 868780225487) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1346 (z : Nat) :
    Floor LowDonors (765050050164101970382642 + 1936465405881733890441216 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2533363137523669) (alpha := 6412351813189632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1349 (z : Nat) :
    Floor LowDonors (484133234869479431545138 + 1225419514659534727544832 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 158335196095230) (alpha := 400771988324352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1350 (z : Nat) :
    Floor LowDonors (1611957307341676315189042 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725411715) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1352 (z : Nat) :
    Floor LowDonors (85005561129346211961394 + 215162822875748210049024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5864266522043) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1353 (z : Nat) :
    Floor LowDonors (18890124695409815603506 + 47813960639055157788672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117574) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1354 (z : Nat) :
    Floor LowDonors (1020066733552130939720242 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 844454379174551) (alpha := 2137450604396544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1355 (z : Nat) :
    Floor LowDonors (726199852304213617333042 + 1838129271989302091317248 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18786842114814) (alpha := 47552535724032)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1356 (z : Nat) :
    Floor LowDonors (747119189613394413874 + 1891079497931380752384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1236993719492) (alpha := 3131031158784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1359 (z : Nat) :
    Floor LowDonors (1721362612869219885502258 + 4357047163233901253492736 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5700067059428226) (alpha := 14427791579676672)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1360 (z : Nat) :
    Floor LowDonors (1494238379226753650482 + 3782158995862761504768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4947974877974) (alpha := 12524124635136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1361 (z : Nat) :
    Floor LowDonors (573787537623086855751730 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1900022353142786) (alpha := 4809263859892224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1363 (z : Nat) :
    Floor LowDonors (1530100100328202727191090 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 316670392190457) (alpha := 801543976648704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1365 (z : Nat) :
    Floor LowDonors (472786362177207535666 + 1196698744784701882368 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1565570176233) (alpha := 3962711310336)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1366 (z : Nat) :
    Floor LowDonors (1291021959651894322449202 + 3267785372425425940119552 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1068762573642773) (alpha := 2705210921189376)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1368 (z : Nat) :
    Floor LowDonors (80688872478243450308914 + 204236585776589121257472 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8349707606583) (alpha := 21134460321792)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1369 (z : Nat) :
    Floor LowDonors (3148354116027525761074 + 7968993439842526298112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10425362706274) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1370 (z : Nat) :
    Floor LowDonors (4197805488035448263218 + 10625324586456701730816 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3475120902089) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1371 (z : Nat) :
    Floor LowDonors (83013243293592062002 + 210119944214597861376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 274887493230) (alpha := 695784701952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1373 (z : Nat) :
    Floor LowDonors (226681496353937814598450 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_35506)
    .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 733033315282) (alpha := 1855425871872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1377 (z : Nat) :
    Floor LowDonors (1813451970772613980569394 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044174) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1378 (z : Nat) :
    Floor LowDonors (45387490770830463111730 + 114883079499331380707328 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 37573684231133) (alpha := 95105071448064)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1379 (z : Nat) :
    Floor LowDonors (2582043919299939958370866 + 6535570744850851880239104 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 19791899511871) (alpha := 50096498540544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1380 (z : Nat) :
    Floor LowDonors (510033366776027907134002 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189587244) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1381 (z : Nat) :
    Floor LowDonors (1611957307341515475994930 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5212681352926) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1383 (z : Nat) :
    Floor LowDonors (71723442202878820557106 + 181543631801412552228864 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23457066088178) (alpha := 59373627899904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1385 (z : Nat) :
    Floor LowDonors (3442725225738183413845810 + 8714094326467802506985472 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11400134118855605) (alpha := 28855583159353344)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1387 (z : Nat) :
    Floor LowDonors (510033366776025491214898 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189587242) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1393 (z : Nat) :
    Floor LowDonors (2295150150492118473656626 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3800044706285194) (alpha := 9618527719784448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1394 (z : Nat) :
    Floor LowDonors (1208967980506137143875378 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7819022029391) (alpha := 19791209299968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1395 (z : Nat) :
    Floor LowDonors (3060200200656154625060914 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 633340784380863) (alpha := 1603087953297408)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1397 (z : Nat) :
    Floor LowDonors (537319102447204911071794 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607809) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1399 (z : Nat) :
    Floor LowDonors (37780249390819094336050 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117574) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1402 (z : Nat) :
    Floor LowDonors (1049451371967237617458 + 2656331146614175432704 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1737560450974) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1403 (z : Nat) :
    Floor LowDonors (4197805487868949548850 + 10625324586456701730816 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607810) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1404 (z : Nat) :
    Floor LowDonors (7083796760778832759090 + 17930235239645684170752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044089) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1405 (z : Nat) :
    Floor LowDonors (765050050164116046629170 + 1936465405881733890441216 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1266681568761856) (alpha := 3206175906594816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1406 (z : Nat) :
    Floor LowDonors (1328211892646034838066 + 3361919107433565782016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1099549972882) (alpha := 2783138807808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1407 (z : Nat) :
    Floor LowDonors (100747331708854730851378 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725411715) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1408 (z : Nat) :
    Floor LowDonors (1208967980506256849050162 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15638044058786) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1409 (z : Nat) :
    Floor LowDonors (765050050164116004889906 + 1936465405881733890441216 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1266681568761856) (alpha := 3206175906594816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1412 (z : Nat) :
    Floor LowDonors (56670374086230802843954 + 143441881917165473366016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 93828264352728) (alpha := 237494511599616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1413 (z : Nat) :
    Floor LowDonors (1530100100328232964050738 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5066726275047436) (alpha := 12824703626379264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1414 (z : Nat) :
    Floor LowDonors (47815628135269334063410 + 121029087867608368152576 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4947974877975) (alpha := 12524124635136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1415 (z : Nat) :
    Floor LowDonors (805978653671044069143346 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_10930)
    .b13824_10930Path
    (r := Row314JointInterior.b13824_10930[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5212681352928) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1416 (z : Nat) :
    Floor LowDonors (1530100100328618690037810 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4947974877975) (alpha := 12524124635136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1417 (z : Nat) :
    Floor LowDonors (1291021959652272011694898 + 3267785372425425940119552 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1099549972881) (alpha := 2783138807808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1418 (z : Nat) :
    Floor LowDonors (1494238379227168448818 + 3782158995862761504768 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 488688876835) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1419 (z : Nat) :
    Floor LowDonors (53792581652178151919410 + 136157723851059414171648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 178127095607180) (alpha := 450868486864896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1420 (z : Nat) :
    Floor LowDonors (573787537623233531253298 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 475005588285817) (alpha := 1202315964973056)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1421 (z : Nat) :
    Floor LowDonors (1813451970759850928132146 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46914132176376) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1422 (z : Nat) :
    Floor LowDonors (107585163304355925985330 + 272315447702118828343296 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 356254191214361) (alpha := 901736973729792)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1423 (z : Nat) :
    Floor LowDonors (191262512541077335074610 + 484116351470433472610304 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[13]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1099549972881) (alpha := 2783138807808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1425 (z : Nat) :
    Floor LowDonors (30258327179350125971506 + 76588719666220920471552 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 100196491279038) (alpha := 253613523861504)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1427 (z : Nat) :
    Floor LowDonors (161377744956533808171058 + 408473171553178242514944 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 534381286821542) (alpha := 1352605460594688)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1429 (z : Nat) :
    Floor LowDonors (1208967980506562243363122 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_16050)
    .b41472_16050Path
    (r := Row314JointInterior.b41472_16050[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2606340676463) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1430 (z : Nat) :
    Floor LowDonors (3060200200657237427243314 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5066726275048713) (alpha := 12824703626379264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1432 (z : Nat) :
    Floor LowDonors (1208967980506566308264242 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15638044058790) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1433 (z : Nat) :
    Floor LowDonors (680044489034945112271666 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235167) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1434 (z : Nat) :
    Floor LowDonors (134329775617080849337138 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3475120902087) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1435 (z : Nat) :
    Floor LowDonors (453362992707945678063922 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1466066630567) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1436 (z : Nat) :
    Floor LowDonors (255016683387642695484466 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 52778398698326) (alpha := 133590662774784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1437 (z : Nat) :
    Floor LowDonors (860681306433308757951538 + 2178523581616950626746368 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 178127095606860) (alpha := 450868486864896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1438 (z : Nat) :
    Floor LowDonors (151120997563191700902706 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5212681352924) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1439 (z : Nat) :
    Floor LowDonors (151120997563191610085938 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470231) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1442 (z : Nat) :
    Floor LowDonors (1530100100327315082338098 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_3762)
    .b41472_3762Path
    (r := Row314JointInterior.b41472_3762[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9895949755944) (alpha := 25048249270272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1445 (z : Nat) :
    Floor LowDonors (37780249390797886474546 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235114) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1446 (z : Nat) :
    Floor LowDonors (3060200200654628687595826 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5066726275044394) (alpha := 12824703626379264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1447 (z : Nat) :
    Floor LowDonors (226681496344787311544626 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 375313057410694) (alpha := 949978046398464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1449 (z : Nat) :
    Floor LowDonors (3060200200654632078053938 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2533363137522199) (alpha := 6412351813189632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1450 (z : Nat) :
    Floor LowDonors (1452399704607570166321714 + 3676258543978604182634496 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1202357895347450) (alpha := 3043362286338048)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1452 (z : Nat) :
    Floor LowDonors (604483990252743897123634 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15638044058776) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1453 (z : Nat) :
    Floor LowDonors (73789549591399969330 + 186773283746309210112 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 30543054800) (alpha := 77309411328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1454 (z : Nat) :
    Floor LowDonors (3148354115899692454450 + 7968993439842526298112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2606340676462) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1459 (z : Nat) :
    Floor LowDonors (37780249390797550767922 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470229) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1460 (z : Nat) :
    Floor LowDonors (75560498781593011814962 + 191255842556220631154688 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 244344438416) (alpha := 618475290624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1461 (z : Nat) :
    Floor LowDonors (2656423785290387410738 + 6723838214867131564032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8796399783061) (alpha := 22265110462464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1463 (z : Nat) :
    Floor LowDonors (18890124695398943967538 + 47813960639055157788672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117556) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1464 (z : Nat) :
    Floor LowDonors (1208967980505534163634482 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470231) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1465 (z : Nat) :
    Floor LowDonors (3223914614681311780577074 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823408) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1466 (z : Nat) :
    Floor LowDonors (113340748172390403183154 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 93828264352670) (alpha := 237494511599616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1467 (z : Nat) :
    Floor LowDonors (170011122258585720754738 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 140742396529006) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1468 (z : Nat) :
    Floor LowDonors (37780249390796829509938 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235112) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1469 (z : Nat) :
    Floor LowDonors (10625695141161740451634 + 26895352859468526256128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 274887493218) (alpha := 695784701952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1472 (z : Nat) :
    Floor LowDonors (2295150150490937961467698 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7600089412566481) (alpha := 19237055439568896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1473 (z : Nat) :
    Floor LowDonors (80688872478196076679730 + 204236585776589121257472 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 66797660852633) (alpha := 169075682574336)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_1261
end CollatzConjecture.R201ReceiptsInterior7
