-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R969ReceiptsInteriorCore

namespace CollatzConjecture.R969ReceiptsInterior4
open CollatzConjecture.R969ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_276 (z : Nat) :
    Floor LowDonors (40271584735126761283378 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388601) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_277 (z : Nat) :
    Floor LowDonors (724888525231922860302130 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9376458994835) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_278 (z : Nat) :
    Floor LowDonors (10309525692187377484209970 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 133354083482115) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_279 (z : Nat) :
    Floor LowDonors (530924212815931060786 + 560319851238927630336 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 219760757689) (alpha := 231928233984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_280 (z : Nat) :
    Floor LowDonors (353949475210863784498 + 373546567492618420224 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 146507171792) (alpha := 154618822656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_281 (z : Nat) :
    Floor LowDonors (157310877871631708722 + 166020696663385964544 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 65114298573) (alpha := 68719476736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_282 (z : Nat) :
    Floor LowDonors (1887730534458806710834 + 1992248359960631574528 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 781371582901) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_283 (z : Nat) :
    Floor LowDonors (10067896183777142452786 + 10625324586456701730816 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4167315108814) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_284 (z : Nat) :
    Floor LowDonors (20135792367553555673650 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217630) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_285 (z : Nat) :
    Floor LowDonors (516058334861018886351154 + 544630895404237656686592 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2289174557) (alpha := 2415919104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_286 (z : Nat) :
    Floor LowDonors (458718519873844437451570 + 484116351470433472610304 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194299) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_287 (z : Nat) :
    Floor LowDonors (61231530942641455644466 + 64621732218373901647872 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 19556346721) (alpha := 20639121408)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_288 (z : Nat) :
    Floor LowDonors (114679629967463164034866 + 121029087867608368152576 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 36626792946) (alpha := 38654705664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_289 (z : Nat) :
    Floor LowDonors (1376155559621079256153906 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 439521515381) (alpha := 463856467968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_290 (z : Nat) :
    Floor LowDonors (27214013752251761709874 + 28720769874832845176832 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 938704642715) (alpha := 990677827584)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_291 (z : Nat) :
    Floor LowDonors (5375607654770084827954 + 5673238493794142257152 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 185423139300) (alpha := 195689447424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_292 (z : Nat) :
    Floor LowDonors (10751215309530345132850 + 11346476987588284514304 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 370846278602) (alpha := 391378894848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_293 (z : Nat) :
    Floor LowDonors (265462106413801558834 + 280159925619463815168 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9156698235) (alpha := 9663676416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_294 (z : Nat) :
    Floor LowDonors (114679629968325347791666 + 121029087867608368152576 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3955693638444) (alpha := 4174708211712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_295 (z : Nat) :
    Floor LowDonors (3775461068911483966258 + 3984496719921263149056 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 130228597148) (alpha := 137438953472)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_296 (z : Nat) :
    Floor LowDonors (33979149620240723628850 + 35860470479291368341504 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374352) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_297 (z : Nat) :
    Floor LowDonors (203874897721482192245554 + 215162822875748210049024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7032344246125) (alpha := 7421703487488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_298 (z : Nat) :
    Floor LowDonors (60407377102668303848242 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554406) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_299 (z : Nat) :
    Floor LowDonors (362444262615960700474162 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12501945326446) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_300 (z : Nat) :
    Floor LowDonors (129014583714096775635250 + 136157723851059414171648 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 139067354474) (alpha := 146767085568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_301 (z : Nat) :
    Floor LowDonors (57339814983805352747314 + 60514543933804184076288 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 61807713098) (alpha := 65229815808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_302 (z : Nat) :
    Floor LowDonors (688077779809627703812402 + 726174527205650208915456 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 741692557206) (alpha := 782757789696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_303 (z : Nat) :
    Floor LowDonors (22652766413504190284338 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 146507171792) (alpha := 154618822656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_304 (z : Nat) :
    Floor LowDonors (2577381423046817363460658 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16669260435262) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_305 (z : Nat) :
    Floor LowDonors (6803503438057467593266 + 7180192468708211294208 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 176007120507) (alpha := 185752092672)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_306 (z : Nat) :
    Floor LowDonors (40821020628391296025138 + 43081154812249267765248 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1056042723055) (alpha := 1114512556032)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_307 (z : Nat) :
    Floor LowDonors (43004861238134631875122 + 45385907950353138057216 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1112538835811) (alpha := 1174136684544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_308 (z : Nat) :
    Floor LowDonors (2831595801694971150898 + 2988372539940947361792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 73253585895) (alpha := 77309411328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_309 (z : Nat) :
    Floor LowDonors (203874897721476598776370 + 215162822875748210049024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5274258184593) (alpha := 5566277615616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_310 (z : Nat) :
    Floor LowDonors (135916598480976145859122 + 143441881917165473366016 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3516172123061) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_311 (z : Nat) :
    Floor LowDonors (10067896183790307951154 + 10625324586456701730816 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194299) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_312 (z : Nat) :
    Floor LowDonors (241629508410647812031026 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6250972663222) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_313 (z : Nat) :
    Floor LowDonors (4349331151391540370260530 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 112517507938033) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_314 (z : Nat) :
    Floor LowDonors (425218964879385708850 + 448762029294263205888 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 417202063428) (alpha := 440301256704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_315 (z : Nat) :
    Floor LowDonors (10205255157094502779186 + 10770288703062316941312 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10012849522316) (alpha := 10567230160896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_316 (z : Nat) :
    Floor LowDonors (755944826451040553266 + 797799163189801254912 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 741692557206) (alpha := 782757789696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_317 (z : Nat) :
    Floor LowDonors (2123696851265716111666 + 2241279404955710521344 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554406) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_318 (z : Nat) :
    Floor LowDonors (8494787405061727602994 + 8965117619822842085376 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217630) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_319 (z : Nat) :
    Floor LowDonors (2516974045924528822834 + 2656331146614175432704 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 32557149285) (alpha := 34359738368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_320 (z : Nat) :
    Floor LowDonors (22652766413477355264562 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 293014343586) (alpha := 309237645312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_321 (z : Nat) :
    Floor LowDonors (45305532827003276040754 + 47813960639055157788672 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 586028687175) (alpha := 618475290624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_322 (z : Nat) :
    Floor LowDonors (161086338940451355433522 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554406) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_323 (z : Nat) :
    Floor LowDonors (644345355761719190034994 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217630) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_324 (z : Nat) :
    Floor LowDonors (33979149620219461835314 + 35860470479291368341504 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_49842)
    .b124416_49842Path
    (r := Row314JointInterior.b124416_49842[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 130228597148) (alpha := 137438953472)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_325 (z : Nat) :
    Floor LowDonors (244926123770295102546226 + 258486928873495606591488 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_49842)
    .b124416_49842Path
    (r := Row314JointInterior.b124416_49842[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2966770228833) (alpha := 3131031158784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_326 (z : Nat) :
    Floor LowDonors (516058334857510787572786 + 544630895404237656686592 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_49842)
    .b124416_49842Path
    (r := Row314JointInterior.b124416_49842[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3337616507437) (alpha := 3522410053632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_327 (z : Nat) :
    Floor LowDonors (101937448860735311799346 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_49842)
    .b124416_49842Path
    (r := Row314JointInterior.b124416_49842[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 659282273072) (alpha := 695784701952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_328 (z : Nat) :
    Floor LowDonors (80543169470273247601714 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_49842)
    .b124416_49842Path
    (r := Row314JointInterior.b124416_49842[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388600) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_329 (z : Nat) :
    Floor LowDonors (5799108201855430575875122 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_49842)
    .b124416_49842Path
    (r := Row314JointInterior.b124416_49842[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 37505835979343) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_330 (z : Nat) :
    Floor LowDonors (2577381423046823726375986 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_49842)
    .b124416_49842Path
    (r := Row314JointInterior.b124416_49842[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16669260435262) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_331 (z : Nat) :
    Floor LowDonors (244926123770160180953650 + 258486928873495606591488 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 792032042290) (alpha := 835884417024)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_332 (z : Nat) :
    Floor LowDonors (1343901913696970539570 + 1418309623448535564288 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4345854825) (alpha := 4586471424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_333 (z : Nat) :
    Floor LowDonors (145141406678596747592242 + 153177439332441840943104 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 469352321356) (alpha := 495338913792)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_334 (z : Nat) :
    Floor LowDonors (3583738436518577504818 + 3782158995862761504768 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11588946204) (alpha := 12230590464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_335 (z : Nat) :
    Floor LowDonors (1592772638454926869042 + 1680959553716782891008 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5150642756) (alpha := 5435817984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_336 (z : Nat) :
    Floor LowDonors (14334953746000443408946 + 15128635983451046019072 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46355784823) (alpha := 48922361856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_337 (z : Nat) :
    Floor LowDonors (15101844275657029780018 + 15937986879685052596224 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 48835723929) (alpha := 51539607552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_338 (z : Nat) :
    Floor LowDonors (1223249386328826616283698 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3955693638444) (alpha := 4174708211712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_339 (z : Nat) :
    Floor LowDonors (40271584735078735479346 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 130228597148) (alpha := 137438953472)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_340 (z : Nat) :
    Floor LowDonors (362444262615923958546994 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374352) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_341 (z : Nat) :
    Floor LowDonors (1087332787847825710449202 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3516172123061) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_342 (z : Nat) :
    Floor LowDonors (644345355761818147553842 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554406) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_343 (z : Nat) :
    Floor LowDonors (62995402204289464114 + 66483263599150104576 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 104300515855) (alpha := 110075314176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_344 (z : Nat) :
    Floor LowDonors (1228991233377466162 + 1297036692682702848 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2034821828) (alpha := 2147483648)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_345 (z : Nat) :
    Floor LowDonors (132731053204094613298 + 140079962809731907584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 219760757689) (alpha := 231928233984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_346 (z : Nat) :
    Floor LowDonors (88487368802827794226 + 93386641873154605056 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 146507171792) (alpha := 154618822656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_347 (z : Nat) :
    Floor LowDonors (176974737605361432370 + 186773283746309210112 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 293014343586) (alpha := 309237645312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_348 (z : Nat) :
    Floor LowDonors (78655438935745394482 + 83010348331692982272 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 130228597148) (alpha := 137438953472)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_349 (z : Nat) :
    Floor LowDonors (344038889904745550038066 + 363087263602825104457728 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 164820568266) (alpha := 173946175488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_350 (z : Nat) :
    Floor LowDonors (611624693164129110311986 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 293014343586) (alpha := 309237645312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_351 (z : Nat) :
    Floor LowDonors (8063411482141127057458 + 8509857740691213385728 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 556269417904) (alpha := 587068342272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_352 (z : Nat) :
    Floor LowDonors (707898950416173867058 + 747093134985236840448 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 48835723929) (alpha := 51539607552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_353 (z : Nat) :
    Floor LowDonors (152906173291112260149298 + 161372117156811157536768 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10548516369189) (alpha := 11132555231232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_354 (z : Nat) :
    Floor LowDonors (76453086645571848733234 + 80686058578405578768384 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 439521515381) (alpha := 463856467968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_355 (z : Nat) :
    Floor LowDonors (4892997545315592324770098 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10548516369189) (alpha := 11132555231232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_356 (z : Nat) :
    Floor LowDonors (161086338940438325661490 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388600) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_357 (z : Nat) :
    Floor LowDonors (86009722476211307259442 + 90771815900706276114432 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 92711569649) (alpha := 97844723712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_358 (z : Nat) :
    Floor LowDonors (1511889652901737548082 + 1595598326379602509824 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 185423139300) (alpha := 195689447424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_359 (z : Nat) :
    Floor LowDonors (24190234446446046890290 + 25529573222073640157184 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2966770228833) (alpha := 3131031158784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_360 (z : Nat) :
    Floor LowDonors (16989574810194206594866 + 17930235239645684170752 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_65202)
    .b124416_65202Path
    (r := Row314JointInterior.b124416_65202[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 65114298573) (alpha := 68719476736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_361 (z : Nat) :
    Floor LowDonors (530924212783149354802 + 560319851238927630336 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_65202)
    .b124416_65202Path
    (r := Row314JointInterior.b124416_65202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3052232743) (alpha := 3221225472)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_362 (z : Nat) :
    Floor LowDonors (5102627578546064490802 + 5385144351531158470656 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_65202)
    .b124416_65202Path
    (r := Row314JointInterior.b124416_65202[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 33001335093) (alpha := 34828517376)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_363 (z : Nat) :
    Floor LowDonors (19113271661399305388338 + 20171514644601394692096 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_65202)
    .b124416_65202Path
    (r := Row314JointInterior.b124416_65202[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 123615426199) (alpha := 130459631616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_364 (z : Nat) :
    Floor LowDonors (471932633585021649202 + 498062089990157893632 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_65202)
    .b124416_65202Path
    (r := Row314JointInterior.b124416_65202[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3052232743) (alpha := 3221225472)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_365 (z : Nat) :
    Floor LowDonors (2831595801723452293426 + 2988372539940947361792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_65202)
    .b124416_65202Path
    (r := Row314JointInterior.b124416_65202[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18313396472) (alpha := 19327352832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_366 (z : Nat) :
    Floor LowDonors (101937448860754400543026 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_65202)
    .b124416_65202Path
    (r := Row314JointInterior.b124416_65202[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 659282273072) (alpha := 695784701952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_367 (z : Nat) :
    Floor LowDonors (20135792367556547608882 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_65202)
    .b124416_65202Path
    (r := Row314JointInterior.b124416_65202[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 130228597148) (alpha := 137438953472)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_276
end CollatzConjecture.R969ReceiptsInterior4
