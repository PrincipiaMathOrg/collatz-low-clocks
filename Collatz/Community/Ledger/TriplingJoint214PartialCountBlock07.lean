import Collatz.Community.Ledger.TriplingJoint214PartialCountTools

namespace CollatzConjecture.TriplingJoint214PartialCountBinder
open TriplingProfile214 TriplingJoint214PartialRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem tally_s82 : Tally s82 19 96 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece525 : Tally (H (L 50992953) (T (T (L 3572233) (L 3572233)) (T (L 3572233) (L 3572233))) (T (L 24647545) (T (T (H (L 5768569) (L 21435497) (L 294977)) (H (L 294977) (L 5768569) (L 21435497))) (T (H (L 21435497) (L 294977) (L 5768569)) (H (L 5768569) (L 21435497) (L 294977)))))) 51 288 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece526 : Tally (L 1933777) 147 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece527 : Tally (L 1704377) 435 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece528 : Tally (T (T (H (L 12357498) (L 163873) (L 524409)) (H (L 524409) (L 12357498) (L 163873))) (T (H (L 163873) (L 524409) (L 42215481)) (H (L 42215481) (L 163873) (L 524409)))) 723 1728 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece529 : Tally (T (T (H (L 524409) (L 12357498) (L 163873)) (H (L 163873) (L 524409) (L 12357498))) (T (L 64437609) (H (L 524409) (L 12357498) (L 163873)))) 1587 1728 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece530 : Tally (H (L 51425537) (L 12359569) (L 52736577)) 243 288 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s83 : Tally s83 51 96 28 :=
  (tally_three (a:=51) (s:=96) piece525 (tally_three (a:=147) (s:=288) piece526 piece527 (tally_two (a:=723) (s:=864) piece528 piece529)) piece530)

private theorem piece531 : Tally (H (L 1769897) (L 1999329) (L 1868225)) 83 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece532 : Tally (H (T (T (L 19105497) (T (L 37266305) (H (L 72033353) (L 38703002) (L 80938081)))) (T (L 35791385) (L 19105497))) (T (T (L 19105497) (L 35791385)) (T (L 19105497) (T (H (L 12652561) (L 75155361) (L 1278257)) (L 37266305)))) (L 24513457)) 179 288 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece533 : Tally (T (T (H (L 32769) (L 1409362) (L 1409362)) (H (L 1409362) (L 32769) (L 1409362))) (T (H (L 1409362) (L 1409362) (L 32769)) (H (L 32769) (L 1409362) (L 1409362)))) 275 1728 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece534 : Tally (T (T (H (L 1409362) (L 32769) (L 1409362)) (H (L 1409362) (L 1409362) (L 32769))) (T (H (L 32769) (L 1409362) (L 1409362)) (H (L 1409362) (L 32769) (L 1409362)))) 1139 1728 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece535 : Tally (L 52113833) 563 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece536 : Tally (T (T (H (L 16254761) (L 16977961) (L 1409362)) (H (L 1409362) (L 16254761) (L 16977961))) (T (H (H (L 10160385) (L 1409362) (L 1409362)) (L 1409362) (L 1409362)) (H (L 16254761) (L 16977961) (L 1409362)))) 851 1728 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece537 : Tally (T (T (H (L 1409362) (L 16254761) (L 16977961)) (H (L 16977961) (L 1409362) (L 16254761))) (T (H (L 1409362) (H (L 10160385) (L 1409362) (L 1409362)) (L 1409362)) (H (L 1409362) (L 1409362) (H (L 1409362) (L 10160385) (L 1409362))))) 1715 1728 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s84 : Tally s84 83 96 53 :=
  (tally_three (a:=83) (s:=96) piece531 piece532 (tally_three (a:=275) (s:=288) (tally_two (a:=275) (s:=864) piece533 piece534) piece535 (tally_two (a:=851) (s:=864) piece536 piece537)))

private theorem piece538 : Tally (H (L 1868225) (L 1769897) (L 1999329)) 11 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece539 : Tally (L 24513457) 107 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece540 : Tally (T (T (L 35266969) (L 59347593)) (T (T (H (L 38703002) (T (H (L 7998169) (L 458938) (L 721065)) (H (L 721065) (L 7998169) (L 458938))) (T (H (L 819394) (L 589962) (L 17797361)) (H (L 17797361) (L 819394) (L 589962)))) (L 65584769)) (L 35358425))) 395 864 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece541 : Tally (T (T (L 35358425) (L 59816193)) (T (L 35266969) (T (H (L 1278257) (L 12652561) (T (L 42772673) (L 85501457))) (H (L 42772673) (L 1278257) (L 12652561))))) 683 864 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece542 : Tally (T (H (H (L 4883618) (L 20744321) (L 21759537)) (H (L 2425418) (L 229425) (L 42281034)) (H (L 32769) (L 45296425) (L 21369945))) (H (H (L 37896689) (L 21369945) (L 32769)) (H (L 21759537) (L 4883618) (L 20744321)) (H (L 42281034) (L 2425418) (L 229425)))) 203 1152 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece543 : Tally (T (H (H (L 68665714) (L 2425418) (L 229425)) (H (L 21369945) (L 32769) (L 45296425)) (H (L 4883618) (L 20744321) (L 21759537))) (H (H (L 20744321) (L 21759537) (L 30573842)) (H (L 229425) (L 30573842) (L 2425418)) (H (L 30573842) (L 21369945) (L 32769)))) 779 1152 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece544 : Tally (T (T (H (L 4620970) (L 32769) (L 40773337)) (H (L 40773337) (L 4620970) (L 32769))) (T (H (L 32769) (L 4620970) (L 4620970)) (H (L 4620970) (L 32769) (L 4620970)))) 491 1728 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece545 : Tally (T (T (H (L 4620970) (L 43583273) (L 41199425)) (H (L 41199425) (L 4620970) (L 43583273))) (T (H (L 4620970) (H (L 4620970) (L 4620970) (L 86027441)) (L 4620970)) (H (L 4620970) (L 4620970) (L 81776113)))) 1067 1728 14 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece546 : Tally (L 55620865) 1643 1728 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s85 : Tally s85 11 96 62 :=
  (tally_three (a:=11) (s:=96) piece538 (tally_three (a:=107) (s:=288) piece539 piece540 piece541) (tally_two (a:=203) (s:=288) (tally_two (a:=203) (s:=576) piece542 piece543) (tally_three (a:=491) (s:=576) piece544 piece545 piece546)))

private theorem piece547 : Tally (H (L 12454873) (L 12454873) (L 12454873)) 43 576 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece548 : Tally (T (H (L 8456201) (L 8456201) (L 8456201)) (H (H (L 5899673) (L 39331193) (L 10783297)) (H (T (L 8456201) (L 46042617)) (L 7735130) (L 20844505)) (H (T (L 46042617) (L 8456201)) (L 77089145) (L 13274273)))) 331 1152 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece549 : Tally (H (L 57090537) (T (H (L 20844505) (L 10881626) (L 7735130)) (L 19534489)) (T (L 19534489) (H (L 5899673) (L 10881626) (L 10783297)))) 907 1152 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece550 : Tally (H (T (L 19534489) (H (L 10881626) (L 10881626) (L 10881626))) (L 57811545) (T (L 19534489) (H (L 10881626) (L 10881626) (L 13798689)))) 139 1152 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece551 : Tally (T (H (H (L 68600161) (L 43455394) (L 13798689)) (H (L 7866233) (L 7407369) (L 30907761)) (L 37732097)) (H (L 8456201) (L 8456201) (L 8456201))) 715 1152 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece552 : Tally (H (L 12454873) (L 12454873) (L 12454873)) 427 576 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece553 : Tally (H (L 2753177) (L 8259545) (L 2753177)) 235 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s86 : Tally s86 43 96 12 :=
  (tally_three (a:=43) (s:=96) (tally_two (a:=43) (s:=288) piece547 (tally_two (a:=331) (s:=576) piece548 piece549)) (tally_two (a:=139) (s:=288) (tally_two (a:=139) (s:=576) piece550 piece551) piece552) piece553)

private theorem piece554 : Tally (T (T (H (L 37896353) (L 163873) (L 4686961)) (H (L 4686961) (L 1343812) (L 163873))) (T (H (L 163873) (L 4686961) (L 1343812)) (H (L 72008866) (L 163873) (L 4686961)))) 75 1728 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece555 : Tally (T (T (H (L 4686961) (L 30772594) (L 163873)) (H (L 163873) (L 4686961) (L 30772594))) (T (H (L 70271737) (L 163873) (L 4686961)) (H (L 4686961) (L 30772594) (L 163873)))) 939 1728 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece556 : Tally (L 1933777) 363 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece557 : Tally (L 1704377) 651 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece558 : Tally (H (L 10164081) (L 3998665) (T (L 54368145) (T (T (H (L 1671569) (L 1606017) (L 30252241)) (H (L 30252241) (L 1671569) (L 1606017))) (L 61323889)))) 171 288 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece559 : Tally (H (T (H (L 10357209) (L 10357209) (L 10422761)) (L 64657209)) (L 3572233) (T (H (L 6588986) (L 294977) (L 5768569)) (H (L 5768569) (L 6588986) (L 294977)))) 267 1152 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece560 : Tally (H (T (H (L 5768569) (L 6588986) (L 294977)) (H (L 294977) (L 5768569) (L 6588986))) (T (H (L 37732993) (L 10422761) (L 10357209)) (L 66174737)) (L 3572233)) 843 1152 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece561 : Tally (H (T (L 3572233) (L 3572233)) (L 54965345) (T (T (H (L 294977) (L 5768569) (L 6588986)) (H (L 6588986) (L 294977) (L 5768569))) (T (L 64568717) (H (L 294977) (L 5768569) (L 6588986))))) 555 576 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s87 : Tally s87 75 96 32 :=
  (tally_three (a:=75) (s:=96) (tally_three (a:=75) (s:=288) (tally_two (a:=75) (s:=864) piece554 piece555) piece556 piece557) piece558 (tally_two (a:=267) (s:=288) (tally_two (a:=267) (s:=576) piece559 piece560) piece561))

private theorem piece562 : Tally (H (L 3998665) (T (L 53490425) (T (L 57652977) (L 25502393))) (L 10164081)) 27 288 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece563 : Tally (H (T (T (L 3572233) (L 3572233)) (T (L 3572233) (L 3572233))) (L 24647545) (T (T (L 35430849) (T (H (L 10422761) (L 10357209) (L 10357209)) (L 66568049))) (T (T (H (L 10357209) (L 10357209) (L 10422761)) (L 65905089)) (T (L 15601369) (L 67256345))))) 123 288 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece564 : Tally (L 1704377) 219 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece565 : Tally (T (T (H (L 163873) (L 4686961) (L 1343812)) (H (L 1343812) (L 163873) (L 4686961))) (T (H (L 4686961) (L 74386802) (L 163873)) (L 66338617))) 507 1728 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece566 : Tally (T (T (H (L 1343812) (L 163873) (L 4686961)) (L 15601369)) (T (H (L 163873) (L 4686961) (L 1343812)) (H (L 73078058) (L 163873) (L 4686961)))) 1371 1728 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece567 : Tally (L 1933777) 795 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s88 : Tally s88 27 96 25 :=
  (tally_three (a:=27) (s:=96) piece562 piece563 (tally_three (a:=219) (s:=288) piece564 (tally_two (a:=507) (s:=864) piece565 piece566) piece567))

private theorem piece568 : Tally (H (L 34971985) (L 57718529) (T (H (L 6687985) (L 44533289) (T (L 83382137) (H (L 5508543) (L 9570586) (L 5508543)))) (H (T (H (L 35422890) (L 9570586) (L 49065665)) (H (L 5508538) (L 5508538) (L 9570586))) (L 6687985) (L 44533289)))) 59 1152 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece569 : Tally (H (T (H (T (H (L 9570586) (L 5508538) (L 5508538)) (H (L 32546564) (L 9570586) (L 49065665))) (L 6687985) (L 4883618)) (H (L 29760602) (H (L 29760602) (L 9570586) (L 29760602)) (L 6687985))) (L 34971985) (L 60635593)) 635 1152 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece570 : Tally (H (L 12662225) (L 26483001) (L 60340609)) 347 1152 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece571 : Tally (H (H (L 32769) (L 17305722) (L 17305722)) (H (H (L 17305722) (L 9570586) (L 17305722)) (L 6687985) (L 79201833)) (H (L 229425) (L 76925265) (L 17305722))) 923 2304 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece572 : Tally (H (H (L 20911082) (L 2425418) (L 229425)) (H (L 71320570) (L 32769) (L 80268417)) (H (L 20911082) (H (L 20911082) (L 20911082) (L 9570586)) (L 6687985))) 2075 2304 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece573 : Tally (H (L 1999329) (L 1868225) (L 1769897)) 155 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece574 : Tally (H (L 25073633) (L 25073633) (L 25073633)) 251 576 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece575 : Tally (H (L 62001713) (H (T (L 45882849) (L 46485497)) (L 1278257) (L 12652561)) (H (L 41723841) (L 76630281) (T (H (L 86744721) (L 589962) (L 46486625)) (L 45882849)))) 539 2304 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece576 : Tally (H (L 39028737) (L 39028737) (L 41723841)) 1691 6912 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece577 : Tally (H (T (L 45951945) (H (L 9767241) (L 87839673) (L 11438817))) (T (H (L 10179193) (L 11110649) (L 88232986)) (L 45951945)) (L 79857745)) 3995 6912 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece578 : Tally (H (L 12652561) (T (H (L 22893201) (T (H (L 3736459) (L 22880201) (L 3670907)) (H (L 3670907) (L 3736459) (L 22880201))) (L 2851505)) (H (L 2851505) (L 32943801) (T (H (L 22880201) (L 3670907) (L 3736459)) (L 90739929)))) (L 1278257)) 6299 6912 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece579 : Tally (H (L 26483001) (L 26483001) (L 61422217)) 1115 1152 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s89 : Tally s89 59 96 51 :=
  (tally_three (a:=59) (s:=96) (tally_two (a:=59) (s:=288) (tally_two (a:=59) (s:=576) piece568 piece569) (tally_two (a:=347) (s:=576) piece570 (tally_two (a:=923) (s:=1152) piece571 piece572))) piece573 (tally_two (a:=251) (s:=288) piece574 (tally_two (a:=539) (s:=576) (tally_two (a:=539) (s:=1152) piece575 (tally_three (a:=1691) (s:=2304) piece576 piece577 piece578)) piece579)))

private theorem piece580 : Tally (H (L 8259545) (L 2753177) (L 2753177)) 91 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece581 : Tally (T (H (L 12553201) (L 12553201) (L 12553201)) (H (T (L 19731145) (H (L 7735130) (L 20844505) (L 80071761))) (T (H (L 39331193) (L 10783297) (L 5899673)) (L 19731145)) (L 61022697))) 187 576 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece582 : Tally (T (T (H (L 15601369) (L 15601369) (L 15601369)) (H (L 27630161) (L 27630161) (L 27630161))) (T (H (L 62700481) (L 37659617) (L 37659617)) (H (L 27826817) (L 27826817) (L 27826817)))) 475 576 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece583 : Tally (T (H (L 25204737) (L 25204737) (L 25204737)) (T (H (L 12553201) (L 12553201) (L 12553201)) (H (T (L 37069649) (L 19731145)) (T (L 19731145) (L 37069649)) (L 61448793)))) 283 288 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s90 : Tally s90 91 96 10 :=
  (tally_three (a:=91) (s:=96) piece580 (tally_two (a:=187) (s:=288) piece581 piece582) piece583)

private theorem piece584 : Tally (T (H (L 15076953) (L 15076953) (L 15076953)) (T (H (L 15666921) (L 15666921) (L 15666921)) (H (L 63257673) (H (L 13274273) (L 45099770) (L 45099770)) (H (L 5899673) (L 45525858) (L 10783297))))) 7 576 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece585 : Tally (T (H (H (L 24945761) (L 43198761) (L 5899673)) (H (L 7735130) (L 44640905) (L 6063555)) (H (L 6063555) (L 13274273) (L 6063555))) (H (H (L 13274273) (L 6063555) (L 6063555)) (H (L 5899673) (L 24945761) (L 43198761)) (H (L 6063555) (L 7735130) (L 44640905)))) 295 1152 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece586 : Tally (H (L 57063009) (L 59127897) (L 61160009)) 871 1152 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece587 : Tally (H (T (L 56014177) (L 36250249)) (L 54342601) (L 55194777)) 151 576 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece588 : Tally (H (T (T (H (L 68174073) (L 6063555) (L 7735130)) (H (L 7735130) (L 75567065) (L 6063555))) (L 25729153)) (L 54637585) (T (T (H (L 38905105) (L 44050937) (L 5899673)) (H (L 5899673) (L 38905105) (L 44050937))) (L 25729153))) 439 576 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s91 : Tally s91 7 144 27 :=
  (tally_two (a:=7) (s:=144) (tally_two (a:=7) (s:=288) piece584 (tally_two (a:=295) (s:=576) piece585 piece586)) (tally_two (a:=151) (s:=288) piece587 piece588))

theorem tally_s92 : Tally s92 55 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece589 : Tally (H (T (L 55883073) (T (H (L 7407369) (L 20157234) (L 7866233)) (H (L 7866233) (L 7407369) (L 20157234)))) (T (T (H (L 68469057) (L 28973977) (L 6063555)) (H (L 6063555) (L 16584649) (L 28973977))) (T (H (L 28973977) (L 74729274) (L 16584649)) (L 66502497))) (L 14749193)) 103 576 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece590 : Tally (H (L 14749193) (T (T (H (L 20157234) (L 7866233) (L 7407369)) (L 15666921)) (L 15076953)) (T (L 15076953) (T (H (L 16584649) (L 75278649) (L 45525858)) (L 15666921)))) 391 576 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece591 : Tally (H (T (T (L 25729153) (T (H (L 16584649) (L 74295865) (L 78695169)) (H (L 6063555) (L 16584649) (L 81046073)))) (L 54899793)) (T (T (T (H (L 7407369) (L 20157234) (L 7866233)) (L 64994801)) (L 36250249)) (L 55358657)) (L 14749193)) 247 288 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s93 : Tally s93 103 144 10 :=
  (tally_two (a:=103) (s:=144) (tally_two (a:=103) (s:=288) piece589 piece590) piece591)

#print axioms tally_s93

end CollatzConjecture.TriplingJoint214PartialCountBinder
