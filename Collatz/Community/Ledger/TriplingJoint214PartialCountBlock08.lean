import Collatz.Community.Ledger.TriplingJoint214PartialCountTools

namespace CollatzConjecture.TriplingJoint214PartialCountBinder
open TriplingProfile214 TriplingJoint214PartialRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem piece592 : Tally (H (H (L 229425) (L 16125786) (L 2425418)) (H (L 16322442) (L 7668737) (L 32769)) (H (L 8946985) (L 4883618) (T (H (L 47787402) (L 31788409) (L 47787402)) (H (L 14192001) (L 32546564) (L 31788409))))) 23 2304 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece593 : Tally (H (H (L 16420770) (H (L 16420770) (L 31788409) (L 16420770)) (L 8946985)) (H (L 2425418) (L 229425) (L 16420770)) (H (L 32769) (L 16420770) (L 7668737))) 1175 2304 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece594 : Tally (H (T (L 62143289) (H (L 7668737) (L 32769) (L 79940657))) (L 58472377) (L 60570041)) 599 1152 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece595 : Tally (T (H (H (L 38178633) (L 8946985) (L 4883618)) (H (L 229425) (L 16125786) (L 2425418)) (H (L 16322442) (L 7668737) (L 32769))) (H (H (L 7668737) (L 32769) (L 78301857)) (H (L 4883618) (L 38178633) (L 8946985)) (H (L 2425418) (L 229425) (L 16125786)))) 311 1152 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece596 : Tally (T (H (L 62405497) (L 64240953) (L 66240289)) (H (H (L 8946985) (L 16908970) (H (L 16908970) (L 85929137) (L 16908970))) (H (L 16908970) (L 2425418) (L 229425)) (H (L 7668737) (L 32769) (L 16908970)))) 887 1152 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece597 : Tally (H (L 1868225) (L 1769897) (L 1999329)) 119 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece598 : Tally (T (T (H (L 56178057) (T (L 63028241) (H (L 13833385) (L 76420147) (L 80661729))) (T (H (L 39790057) (L 1278257) (L 42379361)) (H (L 42379361) (L 39790057) (L 1278257)))) (H (L 26220793) (L 26220793) (L 26220793))) (H (L 25368617) (L 25368617) (L 25368617))) 215 288 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s94 : Tally s94 23 96 57 :=
  (tally_three (a:=23) (s:=96) (tally_two (a:=23) (s:=288) (tally_two (a:=23) (s:=576) (tally_two (a:=23) (s:=1152) piece592 piece593) piece594) (tally_two (a:=311) (s:=576) piece595 piece596)) piece597 piece598)

private theorem piece599 : Tally (T (H (L 458938) (L 721065) (T (H (L 1016049) (L 950497) (L 49583721)) (H (L 49583721) (L 1016049) (L 950497)))) (L 83709899)) 71 20736 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece600 : Tally (T (L 22517105) (H (L 819394) (L 589962) (T (H (L 4391977) (T (H (L 11504372) (L 11635473) (L 11569921)) (L 92624969)) (L 49753961)) (H (L 49753961) (L 4391977) (T (H (L 11635473) (L 11569921) (L 11504372)) (H (L 11504372) (L 11635473) (L 11569921))))))) 6983 20736 17 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece601 : Tally (L 13833385) 13895 20736 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece602 : Tally (T (H (L 22517105) (L 22517105) (L 22517105)) (H (H (L 86384281) (L 9505037) (L 11110649)) (H (L 11438817) (L 9767241) (L 88612545)) (H (T (H (L 90953393) (L 91267035) (L 91707241)) (L 49295099)) (T (L 49295098) (H (L 49553369) (L 49682113) (L 50081721))) (L 32218801)))) 2375 6912 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece603 : Tally (L 26940041) 4679 6912 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece604 : Tally (L 26940041) 1223 6912 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece605 : Tally (H (L 13833385) (H (L 721065) (L 458938) (H (L 950497) (L 89298537) (L 1016049))) (H (H (L 4391977) (H (L 11504372) (L 11569921) (L 11635473)) (H (L 90822289) (L 18354553) (L 18420105))) (L 589962) (L 819394))) 3527 6912 14 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece606 : Tally (H (L 72533282) (T (H (L 13835969) (L 11438817) (L 9767241)) (H (L 9767241) (L 13835969) (L 11438817))) (T (H (L 9505037) (L 11110649) (L 48275097)) (H (L 48275097) (L 9505037) (L 11110649)))) 5831 6912 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece607 : Tally (L 8521753) 647 6912 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece608 : Tally (H (H (L 9505037) (L 11110649) (L 47918505)) (H (L 9767241) (L 48803457) (L 11438817)) (L 84889835)) 4103 13824 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece609 : Tally (H (H (L 32218801) (T (L 89642353) (L 23565937)) (T (L 23565937) (H (L 49682113) (L 50081721) (L 49553369)))) (H (L 47918505) (L 9505037) (L 11110649)) (H (L 11438817) (L 9767241) (L 48803457))) 11015 13824 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece610 : Tally (H (T (L 23565937) (H (T (H (L 11569921) (L 11504372) (L 11635473)) (H (L 11635473) (L 11569921) (L 11504372))) (T (H (L 18420105) (L 18354553) (L 92985505)) (L 92690521)) (L 4391977))) (L 819394) (L 589962)) 1799 41472 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece611 : Tally (H (L 589962) (T (H (L 4391977) (T (L 50212826) (L 50343929)) (T (L 50343929) (L 50212826))) (H (T (H (L 18354553) (L 50409481) (L 18420105)) (H (L 18420105) (L 18354553) (L 50409481))) (L 4391977) (L 91871121))) (L 819394)) 22535 41472 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece612 : Tally (L 13833385) 8711 20736 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece613 : Tally (T (H (L 458938) (L 721065) (T (H (L 950497) (L 91412257) (L 1016049)) (L 23565937))) (L 85315923)) 15623 20736 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece614 : Tally (L 8521753) 5255 6912 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece615 : Tally (L 26940041) 2951 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece616 : Tally (H (L 25270289) (L 25270289) (L 25270289)) 359 576 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece617 : Tally (H (L 24949441) (L 34840881) (L 34840881)) 167 576 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece618 : Tally (H (H (L 16125786) (L 2425418) (L 229425)) (H (L 7668737) (L 32769) (L 16322442)) (H (L 30186690) (H (L 30186691) (L 31819369) (L 30186690)) (L 8946985))) 455 2304 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece619 : Tally (H (T (H (L 31819369) (L 48410145) (L 32546564)) (H (L 86889169) (L 31819369) (L 48410145))) (L 8946985) (L 4883618)) 1607 6912 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece620 : Tally (H (L 229425) (T (L 16125786) (H (L 3048164) (L 17862913) (L 2982610))) (L 2425418)) 3911 6912 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece621 : Tally (H (T (L 16322442) (H (L 87053049) (L 14355881) (L 11274937))) (L 7668737) (L 32769)) 6215 6912 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece622 : Tally (T (H (H (L 16322442) (L 7668737) (L 32769)) (H (L 8946985) (L 4883618) (L 79317913)) (H (L 72336625) (L 2425418) (L 229425))) (H (L 8521753) (L 8521753) (L 8521753))) 1031 1152 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece623 : Tally (H (L 1999329) (L 1868225) (L 1769897)) 263 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s95 : Tally s95 71 96 135 :=
  (tally_three (a:=71) (s:=96) (tally_two (a:=71) (s:=288) (tally_two (a:=71) (s:=576) (tally_two (a:=71) (s:=1152) (tally_three (a:=71) (s:=2304) (tally_three (a:=71) (s:=6912) piece599 piece600 piece601) piece602 piece603) (tally_three (a:=1223) (s:=2304) piece604 piece605 piece606)) (tally_three (a:=647) (s:=1152) (tally_two (a:=647) (s:=3456) piece607 (tally_two (a:=4103) (s:=6912) piece608 piece609)) (tally_two (a:=1799) (s:=3456) (tally_three (a:=1799) (s:=6912) (tally_two (a:=1799) (s:=20736) piece610 piece611) piece612 piece613) piece614) piece615)) piece616) (tally_two (a:=167) (s:=288) piece617 (tally_two (a:=455) (s:=576) (tally_two (a:=455) (s:=1152) piece618 (tally_three (a:=1607) (s:=2304) piece619 piece620 piece621)) piece622)) piece623)

private theorem piece624 : Tally (H (L 1933777) (L 1704377) (T (L 53982065) (T (T (H (L 163873) (L 524409) (L 21074962)) (H (L 1343812) (L 163873) (L 524409))) (T (L 8521753) (H (L 163873) (L 524409) (L 1343812)))))) 39 288 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece625 : Tally (H (L 3998665) (T (L 53719857) (T (L 57784081) (L 60963353))) (L 18682313)) 135 288 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece626 : Tally (T (T (H (L 13108314) (L 426081) (L 77646337)) (H (L 2359866) (L 13108314) (L 426081))) (T (H (L 426081) (L 2359866) (L 41854946)) (H (L 41854946) (L 426081) (L 2359866)))) 231 1728 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece627 : Tally (T (T (H (L 2359866) (H (L 2359868) (L 7897698) (L 2359866)) (L 426081)) (H (L 426081) (L 2359866) (L 2359870))) (T (H (H (L 2359866) (L 2359868) (L 7897698)) (L 426081) (L 79022929)) (L 8521753))) 1095 1728 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece628 : Tally (T (H (L 68305178) (T (H (L 884946) (L 6817401) (L 884946)) (L 84398194)) (L 294977)) (L 8521753)) 519 3456 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece629 : Tally (T (H (L 21074962) (L 294977) (H (L 21074962) (L 21074962) (L 884946))) (H (H (H (L 884946) (L 884946) (L 33005426)) (L 884946) (L 3244817)) (H (L 884946) (L 6817401) (L 884946)) (L 294977))) 2247 3456 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece630 : Tally (T (T (H (L 294977) (L 13108314) (L 13108314)) (H (L 13108314) (L 294977) (L 13108314))) (L 61094458)) 1383 1728 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece631 : Tally (L 18878969) 807 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s96 : Tally s96 39 96 54 :=
  (tally_three (a:=39) (s:=96) piece624 piece625 (tally_three (a:=231) (s:=288) (tally_two (a:=231) (s:=864) piece626 piece627) (tally_two (a:=519) (s:=864) (tally_two (a:=519) (s:=1728) piece628 piece629) piece630) piece631))

private theorem piece632 : Tally (T (T (H (L 294977) (T (H (L 884946) (L 87462738) (L 3244817)) (L 84299866)) (L 21730482)) (H (L 21730482) (L 294977) (L 31104418))) (T (H (L 69648994) (L 21730482) (L 294977)) (H (L 294977) (L 76695836) (L 21730482)))) 87 1728 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece633 : Tally (T (T (H (L 8750170) (L 294977) (L 8750170)) (H (L 8750170) (L 8750170) (L 294977))) (T (L 63880417) (H (L 72683505) (L 294977) (L 8750170)))) 951 1728 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece634 : Tally (L 18878969) 375 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece635 : Tally (T (T (H (L 426081) (L 73763345) (H (L 2359866) (L 2359868) (L 7897698))) (L 65060353)) (T (H (L 39593401) (L 74630945) (L 426081)) (H (L 426081) (L 39593401) (L 81317250)))) 663 1728 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece636 : Tally (T (T (H (L 8750170) (L 426081) (L 41519633)) (H (L 41519633) (L 76524162) (L 426081))) (T (H (L 426081) (L 44935889) (L 8750170)) (H (L 8750170) (L 426081) (L 44935889)))) 1527 1728 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece637 : Tally (T (T (L 56041841) (T (H (L 524409) (L 44240242) (L 163873)) (H (L 163873) (L 524409) (L 44240242)))) (T (T (L 62634929) (H (L 524409) (L 76059946) (L 163873))) (T (H (L 163873) (L 524409) (L 31104418)) (H (L 1343812) (L 163873) (L 524409))))) 183 864 16 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece638 : Tally (L 1933777) 471 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece639 : Tally (L 1704377) 759 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece640 : Tally (H (L 18682313) (L 3998665) (T (T (T (H (L 68829594) (L 1671569) (L 1606017)) (H (L 1606017) (L 31104418) (L 1671569))) (T (L 63814865) (H (L 72619921) (L 1671569) (L 1606017)))) (L 55686417))) 279 288 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s97 : Tally s97 87 96 52 :=
  (tally_three (a:=87) (s:=96) (tally_three (a:=87) (s:=288) (tally_two (a:=87) (s:=864) piece632 piece633) piece634 (tally_two (a:=663) (s:=864) piece635 piece636)) (tally_three (a:=183) (s:=288) piece637 piece638 piece639) piece640)

private theorem piece641 : Tally (T (T (L 61520545) (H (H (L 7897698) (L 2359866) (L 2359868)) (L 426081) (L 79530513))) (T (H (L 39062033) (H (L 2359866) (L 2359868) (L 7897698)) (L 426081)) (H (L 426081) (L 39062033) (H (L 7897698) (L 2359866) (L 2359868))))) 15 1728 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece642 : Tally (T (T (H (H (L 2359866) (L 2359868) (L 7897698)) (L 426081) (L 2359866)) (H (L 2359866) (H (L 7897698) (L 2359866) (L 2359868)) (L 426081))) (L 60236457)) 879 1728 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece643 : Tally (T (H (L 13141562) (L 294977) (L 13141565)) (H (L 13141565) (L 13141562) (L 294977))) 303 3456 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece644 : Tally (T (H (L 294977) (H (L 884946) (L 3244817) (H (L 884946) (L 33005426) (L 884946))) (L 41920498)) (H (L 41920498) (L 294977) (H (H (L 33005426) (L 884946) (L 884946)) (L 884946) (L 3244817)))) 2031 3456 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece645 : Tally (T (T (H (L 68981588) (L 73863153) (L 294977)) (L 65486445)) (T (H (L 40046577) (L 294977) (L 42570580)) (H (L 42570580) (L 40046577) (L 294977)))) 1167 1728 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece646 : Tally (L 18878969) 591 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece647 : Tally (H (L 1704377) (T (L 53654305) (T (T (H (L 524409) (L 1343812) (L 163873)) (H (L 163873) (L 76393065) (L 1343812))) (T (H (L 40147905) (L 163873) (L 524409)) (H (L 524409) (L 40147905) (L 163873))))) (L 1933777)) 111 288 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece648 : Tally (H (T (T (L 35168641) (T (H (L 1671569) (L 1606017) (L 35168641)) (L 66101801))) (L 54768689)) (L 18682313) (L 3998665)) 207 288 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s98 : Tally s98 15 96 56 :=
  (tally_three (a:=15) (s:=96) (tally_three (a:=15) (s:=288) (tally_two (a:=15) (s:=864) piece641 piece642) (tally_two (a:=303) (s:=864) (tally_two (a:=303) (s:=1728) piece643 piece644) piece645) piece646) piece647 piece648)

private theorem piece649 : Tally (H (L 18682313) (L 3998665) (L 52310489)) 63 288 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece650 : Tally (L 18878969) 159 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece651 : Tally (T (T (T (H (L 28318457) (L 43297090) (L 426081)) (H (L 426081) (L 28318457) (L 43297090))) (T (L 63447721) (H (L 28318457) (H (L 2359866) (L 2359868) (L 7897698)) (L 426081)))) (L 55260329)) 447 864 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece652 : Tally (T (T (H (L 294977) (L 14026301) (L 14026298)) (H (L 14026298) (L 294977) (L 14026301))) (T (L 63683761) (H (L 294977) (L 14026301) (L 14026298)))) 735 1728 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece653 : Tally (T (T (H (L 4228281) (L 294977) (L 30121138)) (H (L 30121138) (L 4228281) (L 294977))) (T (H (L 294977) (L 30121138) (L 4228281)) (L 67321897))) 1599 1728 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece654 : Tally (L 1933777) 255 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece655 : Tally (L 1704377) 543 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece656 : Tally (T (T (H (L 163873) (L 10687521) (L 1343812)) (H (L 71244930) (L 163873) (L 10687521))) (T (H (L 10687521) (L 1343812) (L 163873)) (H (L 163873) (L 10687521) (L 81435585)))) 831 1728 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece657 : Tally (T (T (H (L 69517889) (L 163873) (L 524409)) (H (L 524409) (L 1343812) (L 163873))) (T (H (L 163873) (L 524409) (L 79514570)) (L 67518553))) 1695 1728 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s99 : Tally s99 63 96 34 :=
  (tally_three (a:=63) (s:=96) piece649 (tally_three (a:=159) (s:=288) piece650 piece651 (tally_two (a:=735) (s:=864) piece652 piece653)) (tally_three (a:=255) (s:=288) piece654 piece655 (tally_two (a:=831) (s:=864) piece656 piece657)))

theorem tally_s100 : Tally s100 31 144 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s101 : Tally s101 79 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s102 : Tally s102 127 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece658 : Tally (H (L 1999329) (L 1868225) (L 1769897)) 47 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece659 : Tally (H (T (H (L 8587729) (L 13536482) (L 1278257)) (H (L 1278257) (L 8587729) (L 79678449))) (L 19403385) (T (H (L 26150913) (L 26150913) (L 42149931)) (H (L 42149931) (T (H (L 589962) (L 48639577) (L 819394)) (H (L 819394) (L 589962) (L 48639577))) (L 81382801)))) 143 1152 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece660 : Tally (H (L 26150913) (T (H (L 13536482) (L 1278257) (L 8587729)) (H (L 8587729) (T (L 13536482) (H (L 2851505) (L 32943801) (T (H (L 3736459) (L 32954177) (L 3670907)) (L 13536482)))) (L 1278257))) (L 19403385)) 719 1152 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece661 : Tally (H (L 19403385) (L 37397409) (L 37397409)) 431 2304 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece662 : Tally (L 69288457) 1583 20736 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece663 : Tally (T (H (L 721065) (T (H (L 18485662) (L 1016049) (L 950497)) (L 90461753)) (L 458938)) (H (L 458938) (L 721065) (T (H (L 1016049) (L 950497) (L 18485662)) (H (L 18485662) (L 1016049) (L 950497))))) 8495 20736 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece664 : Tally (T (H (L 47590745) (L 819394) (L 589962)) (H (L 589962) (L 47590745) (L 819394))) 15407 20736 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece665 : Tally (L 19403385) 3887 6912 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece666 : Tally (H (L 1278257) (L 8587729) (L 81612233)) 6191 6912 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece667 : Tally (T (H (L 1278257) (L 8587729) (L 13536481)) (H (L 13536481) (L 1278257) (L 8587729))) 1007 3456 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece668 : Tally (L 59380369) 2159 3456 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece669 : Tally (H (T (H (T (H (L 18485662) (L 1016049) (L 950497)) (L 90035665)) (L 458938) (L 721065)) (L 83939329)) (L 44960913) (L 14821585)) 3311 6912 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece670 : Tally (H (L 14821585) (T (H (L 458938) (L 721065) (T (L 89857505) (H (L 950497) (L 18485662) (L 1016049)))) (H (L 3527449) (L 458938) (L 721065))) (L 44960913)) 6767 6912 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece671 : Tally (H (H (L 2425418) (L 229425) (L 1081602)) (H (L 32769) (L 1081602) (L 5375257)) (H (H (L 1081602) (L 1081602) (T (L 6882953) (L 6882953))) (L 8816737) (L 1081602))) 239 2304 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece672 : Tally (H (H (L 8816737) (L 1081602) (H (T (L 6882953) (L 6882953)) (L 1081602) (L 1081602))) (H (L 1081602) (L 2425418) (L 229425)) (H (L 5375257) (L 32769) (L 1081602))) 1391 2304 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece673 : Tally (H (H (L 5375257) (L 32769) (L 1081602)) (H (L 1081602) (H (L 1081602) (L 13142273) (L 1081602)) (L 8816737)) (H (L 2425418) (L 229425) (L 1081602))) 815 2304 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece674 : Tally (H (H (L 229425) (L 1081602) (L 2425418)) (H (L 1081602) (L 5375257) (L 32769)) (H (L 8816737) (L 1081602) (H (L 1081602) (L 1081602) (L 13142273)))) 1967 2304 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece675 : Tally (H (T (H (L 19927801) (H (L 85854465) (L 1081602) (L 1081602)) (L 8816737)) (H (L 8816737) (L 19927801) (H (L 1081602) (T (L 6882953) (L 8606801)) (L 1081602)))) (T (H (L 1081602) (L 5375257) (L 32769)) (H (L 32769) (L 1081602) (L 5375257))) (L 26909089)) 527 1152 16 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece676 : Tally (H (L 26909089) (H (L 5375257) (L 32769) (L 1081602)) (H (L 19927801) (H (L 1081602) (L 1081602) (T (L 6882953) (L 6882953))) (L 8816737))) 1103 2304 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece677 : Tally (H (H (H (L 1081602) (T (L 6882953) (L 6882953)) (L 1081602)) (L 8816737) (L 19927801)) (L 26909089) (H (L 1081602) (L 5375257) (L 32769))) 2255 2304 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s103 : Tally s103 47 96 142 :=
  (tally_three (a:=47) (s:=96) piece658 (tally_two (a:=143) (s:=288) (tally_two (a:=143) (s:=576) piece659 piece660) (tally_two (a:=431) (s:=576) (tally_two (a:=431) (s:=1152) piece661 (tally_three (a:=1583) (s:=2304) (tally_three (a:=1583) (s:=6912) piece662 piece663 piece664) piece665 piece666)) (tally_three (a:=1007) (s:=1152) piece667 piece668 (tally_two (a:=3311) (s:=3456) piece669 piece670)))) (tally_two (a:=239) (s:=288) (tally_two (a:=239) (s:=576) (tally_two (a:=239) (s:=1152) piece671 piece672) (tally_two (a:=815) (s:=1152) piece673 piece674)) (tally_two (a:=527) (s:=576) piece675 (tally_two (a:=1103) (s:=1152) piece676 piece677))))

#print axioms tally_s103

end CollatzConjecture.TriplingJoint214PartialCountBinder
