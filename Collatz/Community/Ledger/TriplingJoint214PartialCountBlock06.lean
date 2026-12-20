import Collatz.Community.Ledger.TriplingJoint214PartialCountTools

namespace CollatzConjecture.TriplingJoint214PartialCountBinder
open TriplingProfile214 TriplingJoint214PartialRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem piece451 : Tally (T (T (T (L 36676337) (H (L 70599497) (L 9341153) (L 426081))) (T (H (L 426081) (L 74204858) (L 9341153)) (H (L 9341153) (L 426081) (L 80841233)))) (T (L 35627505) (L 35627505))) 69 864 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece452 : Tally (T (L 53580273) (T (T (L 62722545) (L 36676337)) (T (H (L 40112138) (L 4228281) (L 294977)) (H (L 294977) (L 40112138) (L 4228281))))) 357 864 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece453 : Tally (L 18915449) 645 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece454 : Tally (H (L 1704377) (T (T (L 1717753) (L 24778651)) (T (T (L 62864361) (L 15246017)) (L 15246017))) (L 1933777)) 165 288 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece455 : Tally (H (L 18745769) (L 18745769) (L 3998665)) 261 288 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s68 : Tally s68 69 96 18 :=
  (tally_three (a:=69) (s:=96) (tally_three (a:=69) (s:=288) piece451 piece452 piece453) piece454 piece455)

theorem tally_s69 : Tally s69 37 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s70 : Tally s70 85 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s71 : Tally s71 133 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s72 : Tally s72 13 144 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s73 : Tally s73 61 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s74 : Tally s74 109 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece456 : Tally (H (L 1769897) (L 1999329) (L 1868225)) 29 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece457 : Tally (T (H (T (L 19337833) (L 19337833)) (L 19337833) (L 19337833)) (H (L 12782633) (L 12782633) (L 12782633))) 125 576 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece458 : Tally (L 35304945) 413 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece459 : Tally (T (H (L 1212706) (L 1212706) (L 30051593)) (H (L 30051593) (L 1212706) (L 1212706))) 1565 3456 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece460 : Tally (H (L 3113713) (T (H (T (L 49131217) (L 90058529)) (L 458938) (L 721065)) (H (L 721065) (T (H (L 462306) (L 1016049) (L 950497)) (H (L 950497) (L 462306) (L 1016049))) (L 458938))) (L 2523737)) 2717 6912 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece461 : Tally (H (L 2523737) (L 3113713) (T (H (L 458938) (L 721065) (T (H (L 950497) (L 462306) (L 1016049)) (H (L 1016049) (L 950497) (L 462306)))) (H (T (H (L 1016049) (L 950497) (L 462306)) (H (L 462306) (L 1016049) (L 950497))) (L 458938) (L 721065)))) 6173 6912 17 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece462 : Tally (T (H (L 13013721) (L 13013721) (L 13013721)) (H (H (L 1278257) (L 2589297) (L 78841025)) (H (T (L 13013721) (H (T (L 49131217) (L 90222369)) (L 458938) (L 721065))) (L 2523737) (L 3113713)) (H (L 1212706) (L 1212706) (L 30051593)))) 989 1152 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece463 : Tally (H (T (L 36741889) (H (L 32769) (L 98322) (L 98322))) (L 57947961) (T (L 36741889) (H (H (L 11142761) (L 98322) (L 98322)) (L 98322) (L 98322)))) 221 1152 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece464 : Tally (T (H (H (L 38471457) (L 98322) (L 98322)) (H (L 229425) (L 98322) (L 98322)) (H (L 98322) (L 98322) (L 32769))) (H (H (L 98322) (L 32769) (L 98322)) (H (L 98322) (L 38471457) (L 98322)) (H (L 98322) (L 229425) (L 98322)))) 797 1152 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece465 : Tally (H (L 25434169) (L 25434169) (L 25434169)) 509 576 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s75 : Tally s75 29 96 55 :=
  (tally_three (a:=29) (s:=96) piece456 (tally_two (a:=125) (s:=288) piece457 (tally_two (a:=413) (s:=576) (tally_three (a:=413) (s:=1152) piece458 piece459 (tally_two (a:=2717) (s:=3456) piece460 piece461)) piece462)) (tally_two (a:=221) (s:=288) (tally_two (a:=221) (s:=576) piece463 piece464) piece465))

private theorem piece466 : Tally (H (L 52998785) (L 54145945) (L 55063673)) 77 576 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece467 : Tally (H (L 56465553) (T (H (L 98322) (L 98322) (L 32769)) (H (L 32769) (L 98322) (L 98322))) (L 60364945)) 365 1152 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece468 : Tally (H (L 57221521) (T (H (L 69764897) (L 6653521) (L 98322)) (H (L 98322) (L 76941089) (L 6653521))) (T (H (L 98322) (L 32769) (L 79240649)) (H (L 98322) (L 98322) (L 32769)))) 941 1152 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece469 : Tally (H (L 1868225) (L 1769897) (L 1999329)) 173 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece470 : Tally (H (T (T (L 56309161) (L 34902577)) (L 34902577)) (T (T (T (H (L 19993354) (L 2523737) (L 3113713)) (H (L 3113713) (L 19993354) (L 2523737))) (T (H (L 2523737) (L 3113713) (L 19993354)) (H (L 19993354) (L 2523737) (L 3113713)))) (T (L 36086369) (L 36086369))) (L 52802129)) 269 288 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s76 : Tally s76 77 96 21 :=
  (tally_three (a:=77) (s:=96) (tally_two (a:=77) (s:=288) piece466 (tally_two (a:=365) (s:=576) piece467 piece468)) piece469 piece470)

theorem tally_s77 : Tally s77 45 96 14 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece471 : Tally (H (L 1933777) (L 1704377) (T (T (L 15250969) (T (H (L 524409) (L 74652802) (L 163873)) (L 15253337))) (T (L 58111841) (L 12782633)))) 93 288 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece472 : Tally (L 3998665) 189 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece473 : Tally (T (T (L 56669697) (T (H (L 1606017) (T (H (L 3474249) (L 1540465) (L 1474913)) (H (L 1474913) (L 3474249) (L 1540465))) (L 1671569)) (H (L 1671569) (L 1606017) (T (H (L 1540465) (L 1474913) (L 3474249)) (H (L 3474249) (L 1540465) (L 1474913)))))) (L 25507001)) 477 864 14 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece474 : Tally (L 52539921) 765 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece475 : Tally (T (T (T (H (L 38118481) (L 9341153) (L 426081)) (H (L 426081) (L 38118481) (L 9341153))) (T (L 27761265) (H (L 72093721) (L 9341153) (L 426081)))) (T (T (L 37135201) (H (L 9341153) (L 426081) (L 80497849))) (L 12782633))) 285 864 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece476 : Tally (T (L 12782633) (T (H (L 69911202) (L 74565393) (L 294977)) (L 37135201))) 573 1728 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece477 : Tally (H (L 6593354) (L 294977) (T (H (L 884946) (H (L 884946) (L 18289002) (L 884946)) (L 3244817)) (H (L 3244817) (L 884946) (H (L 884946) (L 884946) (L 18289002))))) 1437 6912 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece478 : Tally (H (T (H (L 3244817) (L 884946) (H (L 18289002) (L 884946) (L 884946))) (H (H (L 884946) (L 884946) (L 18289002)) (L 3244817) (L 884946))) (L 6593354) (L 294977)) 4893 6912 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece479 : Tally (T (H (L 294977) (T (L 27761265) (H (L 884946) (H (L 884946) (L 884946) (L 18289002)) (L 3244817))) (L 6593354)) (L 27761265)) 3165 3456 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece480 : Tally (L 52867681) 861 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s78 : Tally s78 93 96 61 :=
  (tally_three (a:=93) (s:=96) piece471 (tally_three (a:=189) (s:=288) piece472 piece473 piece474) (tally_three (a:=285) (s:=288) piece475 (tally_two (a:=573) (s:=864) piece476 (tally_two (a:=1437) (s:=1728) (tally_two (a:=1437) (s:=3456) piece477 piece478) piece479)) piece480))

private theorem piece481 : Tally (L 1704377) 3 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece482 : Tally (T (T (H (L 524409) (L 1343812) (L 163873)) (H (L 163873) (L 524409) (L 28845465))) (T (H (L 28845465) (L 163873) (L 524409)) (H (L 524409) (L 1343812) (L 163873)))) 291 1728 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece483 : Tally (T (T (H (L 163873) (L 524409) (L 30022809)) (H (L 30022809) (L 163873) (L 524409))) (T (H (L 524409) (L 30022809) (L 163873)) (L 15253449))) 1155 1728 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece484 : Tally (L 1933777) 579 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece485 : Tally (H (T (T (T (H (L 1606017) (L 30252241) (L 1671569)) (L 25502393)) (L 58800137)) (T (L 35693057) (L 35693057))) (L 10164081) (L 3998665)) 99 288 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece486 : Tally (L 24647545) 195 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece487 : Tally (L 10422761) 483 20736 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece488 : Tally (T (H (L 46968001) (L 6129106) (L 2064882)) (H (L 2064882) (L 46968001) (L 6129106))) 7395 20736 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece489 : Tally (T (H (L 22943193) (L 9832793) (T (H (L 14454209) (L 14519761) (L 14618091)) (H (L 14618091) (L 14454209) (L 14519761)))) (H (T (L 89511249) (L 90330649)) (L 22943193) (L 9832793))) 14307 20736 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece490 : Tally (T (H (T (H (L 14454209) (L 14519761) (L 14618091)) (H (L 14618091) (L 14454209) (L 14519761))) (L 22943193) (L 9832793)) (H (L 9832793) (T (H (L 14519761) (L 14618091) (L 14454209)) (H (L 14454209) (L 14519761) (L 14618091))) (L 22943193))) 3939 20736 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece491 : Tally (L 10422761) 10851 20736 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece492 : Tally (H (L 6129106) (L 2064882) (H (T (H (L 10095001) (L 2064882) (L 2064882)) (H (L 2064882) (L 10095001) (L 2064882))) (L 2064882) (L 6129106))) 17763 41472 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece493 : Tally (H (H (L 2064882) (L 6129106) (T (H (L 2064882) (L 2064882) (L 10095001)) (H (L 10095001) (L 2064882) (L 2064882)))) (L 6129106) (L 2064882)) 38499 41472 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece494 : Tally (L 59455657) 2211 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece495 : Tally (T (L 62888497) (H (T (L 82759393) (H (L 6129106) (L 2064882) (L 88757401))) (L 45226545) (L 80596177))) 1347 3456 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece496 : Tally (L 10422761) 3075 20736 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece497 : Tally (H (L 6129106) (L 2064882) (H (L 6129106) (T (H (L 2064882) (L 2064882) (L 10095001)) (H (L 10095001) (L 2064882) (L 2064882))) (L 2064882))) 9987 41472 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece498 : Tally (H (H (T (H (L 10095001) (L 2064882) (L 2064882)) (H (L 2064882) (L 10095001) (L 2064882))) (L 2064882) (L 6129106)) (L 6129106) (L 2064882)) 30723 41472 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece499 : Tally (L 45226545) 16899 20736 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece500 : Tally (L 67125241) 6531 6912 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece501 : Tally (T (T (L 3572233) (L 3572233)) (T (L 3572233) (L 3572233))) 771 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s79 : Tally s79 3 96 73 :=
  (tally_three (a:=3) (s:=96) (tally_three (a:=3) (s:=288) piece481 (tally_two (a:=291) (s:=864) piece482 piece483) piece484) piece485 (tally_three (a:=195) (s:=288) piece486 (tally_two (a:=483) (s:=864) (tally_two (a:=483) (s:=1728) (tally_two (a:=483) (s:=3456) (tally_three (a:=483) (s:=6912) piece487 piece488 piece489) (tally_three (a:=3939) (s:=6912) piece490 piece491 (tally_two (a:=17763) (s:=20736) piece492 piece493))) piece494) (tally_two (a:=1347) (s:=1728) piece495 (tally_two (a:=3075) (s:=3456) (tally_three (a:=3075) (s:=6912) piece496 (tally_two (a:=9987) (s:=20736) piece497 piece498) piece499) piece500))) piece501))

private theorem piece502 : Tally (T (T (L 25594857) (L 25594857)) (T (L 25594857) (L 60263489))) 35 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece503 : Tally (L 24513457) 323 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece504 : Tally (T (T (H (L 8685337) (L 39527849) (L 21927137)) (H (L 21927137) (L 8685337) (L 45361977))) (T (H (L 39527849) (L 21927137) (L 8685337)) (H (L 8685337) (L 45361977) (L 21927137)))) 611 1728 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece505 : Tally (T (H (L 38839553) (L 8685337) (L 38839553)) (H (T (H (L 458938) (L 721065) (L 7998169)) (H (L 7998169) (L 458938) (L 721065))) (L 76499177) (L 8685337))) 1475 3456 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece506 : Tally (H (L 8685337) (T (L 46246929) (H (L 721065) (L 7998169) (L 458938))) (T (H (L 819394) (L 589962) (L 17797361)) (L 46246929))) 3203 6912 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece507 : Tally (H (T (H (L 17797361) (L 819394) (L 589962)) (H (L 589962) (L 17797361) (L 819394))) (L 8685337) (T (H (L 458938) (L 721065) (L 7998169)) (H (L 7998169) (L 458938) (L 721065)))) 6659 6912 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece508 : Tally (H (L 53129889) (T (L 15338561) (L 15338561)) (T (T (L 15338561) (L 15338561)) (L 15338561))) 131 576 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece509 : Tally (T (H (H (L 19861329) (L 4883618) (L 21825665)) (H (L 39986714) (L 2425418) (L 229425)) (H (L 22086657) (L 32769) (L 21501050))) (H (H (L 32769) (L 21501050) (L 22086657)) (H (L 21825665) (L 19861329) (L 4883618)) (H (L 229425) (L 39986714) (L 2425418)))) 419 1152 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece510 : Tally (H (H (L 229425) (T (H (L 17862913) (L 2982610) (L 3048164)) (H (L 3048164) (L 17862913) (L 2982610))) (L 2425418)) (H (L 21501050) (L 22086657) (L 32769)) (H (L 19861329) (L 4883618) (L 21825665))) 995 2304 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece511 : Tally (H (H (L 4883618) (L 21825665) (L 19861329)) (H (L 2425418) (L 229425) (T (H (L 2982610) (L 3048164) (L 17862913)) (H (L 17862913) (L 2982610) (L 3048164)))) (H (L 32769) (L 21501050) (L 22086657))) 2147 2304 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece512 : Tally (H (L 1868225) (L 1769897) (L 1999329)) 227 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s80 : Tally s80 35 96 60 :=
  (tally_three (a:=35) (s:=96) (tally_three (a:=35) (s:=288) piece502 piece503 (tally_two (a:=611) (s:=864) piece504 (tally_two (a:=1475) (s:=1728) piece505 (tally_two (a:=3203) (s:=3456) piece506 piece507)))) (tally_two (a:=131) (s:=288) piece508 (tally_two (a:=419) (s:=576) piece509 (tally_two (a:=995) (s:=1152) piece510 piece511))) piece512)

private theorem piece513 : Tally (T (H (L 26971833) (L 26971833) (L 26971833)) (H (H (L 38604473) (L 22320449) (L 78072425)) (H (L 13798689) (L 22320449) (L 39162785)) (H (L 42084377) (L 7866233) (L 7407369)))) 67 1152 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece514 : Tally (T (H (L 36936201) (L 36936201) (L 66034185)) (H (H (L 39162785) (L 13798689) (L 22320449)) (H (L 7407369) (L 42084377) (L 7866233)) (H (L 38604473) (L 22320449) (L 81874441)))) 643 1152 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece515 : Tally (H (H (L 68108521) (L 73476409) (T (H (L 47426866) (L 48705129) (L 48213489)) (H (L 48213489) (L 47426866) (L 48705129)))) (H (L 39888385) (L 43455395) (L 13798689)) (H (L 7866233) (L 7407369) (L 30907761))) 355 2304 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece516 : Tally (H (H (L 7407369) (L 30907761) (L 7866233)) (L 64830921) (H (L 13798689) (L 39888385) (L 28855746))) 1507 2304 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece517 : Tally (H (L 57183257) (L 5508121) (L 5508121)) 931 1152 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece518 : Tally (H (L 2753177) (L 2753177) (L 8259545)) 163 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece519 : Tally (H (L 25139185) (L 25139185) (L 25139185)) 259 576 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece520 : Tally (H (L 5508121) (L 5508121) (L 5508121)) 547 1152 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece521 : Tally (H (L 13274273) (T (H (L 17928466) (L 32775993) (L 17928468)) (H (L 17928468) (L 17928466) (L 32775993))) (T (H (L 47492417) (L 23467610) (L 23467610)) (H (L 23467610) (L 47492417) (L 23467610)))) 1123 6912 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece522 : Tally (H (L 5899673) (T (H (L 47197433) (T (H (L 23762593) (L 23828145) (L 24090353)) (H (L 24090353) (L 23762593) (L 23828145))) (L 48049609)) (H (L 48049609) (L 47197433) (T (H (L 23828145) (L 24090353) (L 23762593)) (H (L 23762593) (L 23828145) (L 24090353))))) (L 10783297)) 3427 6912 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece523 : Tally (H (T (H (L 32022145) (L 32382682) (L 32612113)) (H (L 32612113) (L 32022145) (L 32382682))) (L 7735130) (L 20844505)) 5731 6912 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece524 : Tally (H (H (L 7735130) (L 74467065) (T (H (L 32382682) (L 32612113) (L 32022145)) (L 85447025))) (H (L 71484449) (L 13274273) (T (L 83513241) (H (L 17928466) (L 32775993) (L 89216265)))) (H (L 10783297) (L 5899673) (L 82398857))) 2275 2304 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s81 : Tally s81 67 96 46 :=
  (tally_three (a:=67) (s:=96) (tally_two (a:=67) (s:=288) (tally_two (a:=67) (s:=576) piece513 piece514) (tally_two (a:=355) (s:=576) (tally_two (a:=355) (s:=1152) piece515 piece516) piece517)) piece518 (tally_two (a:=259) (s:=288) piece519 (tally_two (a:=547) (s:=576) piece520 (tally_two (a:=1123) (s:=1152) (tally_three (a:=1123) (s:=2304) piece521 piece522 piece523) piece524))))

#print axioms tally_s81

end CollatzConjecture.TriplingJoint214PartialCountBinder
