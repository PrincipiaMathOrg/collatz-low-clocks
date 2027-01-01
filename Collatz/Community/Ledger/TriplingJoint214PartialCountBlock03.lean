import Collatz.Community.Ledger.TriplingJoint214PartialCountTools

namespace CollatzConjecture.TriplingJoint214PartialCountBinder
open TriplingProfile214 TriplingJoint214PartialRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem piece248 : Tally (H (L 1769897) (L 1999329) (L 1868225)) 2 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece249 : Tally (T (T (H (T (H (T (L 82414473) (H (L 589962) (L 14257553) (L 88593523))) (L 4113905) (L 77503761)) (L 37161905)) (T (L 37161905) (H (L 71582779) (L 12404913) (L 5014161))) (L 25663601)) (H (L 360529) (L 360529) (L 360529))) (H (L 360529) (L 360529) (L 360529))) 98 288 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece250 : Tally (H (L 360529) (L 360529) (L 360529)) 194 576 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece251 : Tally (T (H (H (L 4162545) (L 229425) (L 13929794)) (H (L 32769) (L 13929794) (L 13929794)) (H (L 71812209) (L 39003433) (L 13929794))) (H (H (L 39003433) (L 13929794) (L 78517121)) (H (L 13929794) (L 4162545) (L 229425)) (H (L 72881433) (L 32769) (L 81698249)))) 482 1152 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece252 : Tally (H (L 360529) (L 360529) (L 360529)) 1058 1152 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s28 : Tally s28 2 96 26 :=
  (tally_three (a:=2) (s:=96) piece248 piece249 (tally_two (a:=194) (s:=288) piece250 (tally_two (a:=482) (s:=576) piece251 piece252)))

private theorem piece253 : Tally (T (T (H (L 360529) (L 360529) (L 360529)) (T (H (H (L 20058906) (L 73745993) (L 20058906)) (H (L 10783297) (L 5899673) (L 79088481)) (H (L 71877761) (L 20058906) (L 20058906))) (H (L 27695713) (L 27695713) (L 27695713)))) (H (L 360529) (L 360529) (L 360529))) 34 288 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece254 : Tally (H (T (L 360529) (T (L 57325217) (L 360529))) (L 12225441) (L 12399105)) 130 288 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece255 : Tally (H (L 34250913) (L 2753177) (L 2753177)) 226 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s29 : Tally s29 34 96 13 :=
  (tally_three (a:=34) (s:=96) piece253 piece254 piece255)

private theorem piece256 : Tally (H (L 1933777) (L 1704377) (T (L 360529) (T (T (H (L 13470929) (L 74073754) (L 163873)) (H (L 163873) (L 13470929) (L 80825609))) (L 360529)))) 66 288 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece257 : Tally (H (L 4457529) (L 51720521) (T (T (L 56866353) (L 360529)) (L 360529))) 162 288 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece258 : Tally (H (T (L 360529) (T (L 26122465) (L 360529))) (L 33923153) (L 12323769)) 258 288 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s30 : Tally s30 66 96 12 :=
  (tally_three (a:=66) (s:=96) piece256 piece257 piece258)

private theorem piece259 : Tally (H (L 50933897) (T (T (T (L 61606313) (H (L 15537353) (L 20419441) (L 20812753))) (T (H (L 20812753) (L 15537353) (L 20419441)) (H (L 20419441) (L 20812753) (L 15537353)))) (L 360529)) (L 4457529)) 18 288 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece260 : Tally (H (L 33923153) (L 12323769) (T (T (L 26122465) (L 26122465)) (L 360529))) 114 288 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece261 : Tally (H (T (L 360529) (T (T (H (L 163873) (L 13470929) (L 77927561)) (H (L 29957257) (L 163873) (L 13470929))) (T (H (L 13470929) (L 29957257) (L 163873)) (H (L 163873) (L 13470929) (L 29957257))))) (L 1933777) (L 1704377)) 210 288 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s31 : Tally s31 18 96 20 :=
  (tally_three (a:=18) (s:=96) piece259 piece260 piece261)

private theorem piece262 : Tally (H (H (L 3375922) (L 4162545) (L 229425)) (H (L 69976753) (L 32769) (L 12391209)) (H (L 3375922) (L 76125265) (L 9210049))) 50 2304 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece263 : Tally (H (H (H (L 3375923) (L 3375922) (L 4097649)) (L 9210049) (L 3375922)) (H (L 229425) (L 3375922) (L 4162545)) (H (L 12391209) (L 3375922) (L 32769))) 1202 2304 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece264 : Tally (H (H (L 12391209) (L 3375922) (L 32769)) (H (L 40076585) (L 3375922) (H (L 3375923) (L 3375922) (L 4097649))) (H (L 3375922) (L 39134537) (L 229425))) 626 2304 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece265 : Tally (H (H (L 39134537) (L 229425) (L 3375922)) (H (L 32769) (L 12391209) (L 3375922)) (H (H (L 3375922) (L 4097649) (L 3375923)) (L 40076585) (L 3375922))) 1778 2304 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece266 : Tally (H (L 360529) (L 360529) (L 360529)) 338 576 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece267 : Tally (H (L 1868225) (L 1769897) (L 1999329)) 146 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece268 : Tally (L 25663601) 242 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece269 : Tally (H (T (H (L 589962) (L 14257553) (L 819394)) (H (L 819394) (L 589962) (L 14257553))) (L 30840146) (T (H (T (H (L 1016049) (L 950497) (L 10029454)) (H (L 10029454) (L 1016049) (L 950497))) (L 458938) (L 721065)) (L 85202209))) 1394 6912 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece270 : Tally (H (T (L 46017497) (H (L 458938) (L 721065) (T (H (L 1016049) (L 950497) (L 10029454)) (H (L 10029454) (L 1016049) (L 950497))))) (T (H (L 14257553) (L 819394) (L 589962)) (L 46017497)) (L 30840146)) 4850 6912 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece271 : Tally (T (H (L 2654850) (L 5014161) (L 30444521)) (H (L 30444521) (L 2654850) (L 5014161))) 2546 3456 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece272 : Tally (T (L 62208841) (H (L 5014161) (L 30444521) (L 2654850))) 818 3456 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece273 : Tally (L 25663601) 1970 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece274 : Tally (H (L 70435617) (L 75240737) (L 79168089)) 3122 6912 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece275 : Tally (T (H (L 819394) (L 589962) (L 14257553)) (H (L 14257553) (L 819394) (L 589962))) 6578 20736 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece276 : Tally (L 30840146) 13490 20736 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece277 : Tally (T (H (L 721065) (T (H (L 1016049) (L 950497) (L 10029454)) (H (L 10029454) (L 1016049) (L 950497))) (L 458938)) (H (L 458938) (L 721065) (T (H (L 950497) (L 10029454) (L 1016049)) (H (L 1016049) (L 950497) (L 10029454))))) 20402 20736 16 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece278 : Tally (H (L 360529) (L 360529) (L 360529)) 530 576 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s32 : Tally s32 50 96 86 :=
  (tally_three (a:=50) (s:=96) (tally_two (a:=50) (s:=288) (tally_two (a:=50) (s:=576) (tally_two (a:=50) (s:=1152) piece262 piece263) (tally_two (a:=626) (s:=1152) piece264 piece265)) piece266) piece267 (tally_two (a:=242) (s:=288) (tally_two (a:=242) (s:=576) (tally_three (a:=242) (s:=1152) piece268 (tally_two (a:=1394) (s:=3456) piece269 piece270) piece271) (tally_three (a:=818) (s:=1152) piece272 piece273 (tally_two (a:=3122) (s:=3456) piece274 (tally_three (a:=6578) (s:=6912) piece275 piece276 piece277)))) piece278))

theorem tally_s33 : Tally s33 82 96 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s34 : Tally s34 10 96 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece279 : Tally (H (T (T (L 360529) (L 10191369)) (T (L 10191369) (L 10191369))) (T (T (T (H (L 294977) (L 8555089) (L 29593611)) (H (L 29593611) (L 294977) (L 8555089))) (L 59218281)) (T (L 360529) (T (H (L 294977) (L 8555089) (L 29593611)) (L 8568801)))) (L 12323769)) 42 288 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece280 : Tally (L 1704377) 138 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece281 : Tally (T (L 360529) (T (H (L 20976633) (L 13339825) (L 163873)) (H (L 163873) (L 20976633) (L 13339825)))) 426 1728 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece282 : Tally (T (T (H (L 13339825) (L 163873) (L 41490793)) (H (L 41490793) (L 13339825) (L 163873))) (T (H (L 163873) (L 20976633) (L 13339825)) (H (L 13339825) (L 163873) (L 20976633)))) 1290 1728 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece283 : Tally (L 1933777) 714 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece284 : Tally (H (L 34316465) (L 51982729) (L 4457529)) 234 288 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s35 : Tally s35 42 96 20 :=
  (tally_three (a:=42) (s:=96) piece279 (tally_three (a:=138) (s:=288) piece280 (tally_two (a:=426) (s:=864) piece281 piece282) piece283) piece284)

private theorem piece285 : Tally (H (L 1999329) (L 1868225) (L 1769897)) 74 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece286 : Tally (T (T (L 360529) (T (H (L 2654850) (L 5014161) (L 41782635)) (H (L 41782635) (L 2654850) (L 5014161)))) (T (L 35717985) (T (L 37424689) (H (L 5014161) (L 77351355) (L 31051225))))) 170 864 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece287 : Tally (L 33819529) 458 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece288 : Tally (T (T (T (H (L 28380305) (L 17174618) (L 6554721)) (H (L 6554721) (L 28380305) (L 17174618))) (L 360529)) (T (T (H (L 69354009) (L 28380305) (L 78498513)) (L 37424689)) (L 35717985))) 746 864 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece289 : Tally (H (H (L 229425) (L 655514) (L 655514)) (H (L 655514) (L 655514) (L 32769)) (H (L 655514) (L 655514) (H (L 655515) (L 655514) (L 4097649)))) 266 2304 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece290 : Tally (H (H (L 655514) (H (L 655514) (L 4097649) (L 655515)) (L 655514)) (H (L 655514) (L 229425) (L 655514)) (H (L 32769) (L 655514) (L 655514))) 1418 2304 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece291 : Tally (T (H (H (L 32769) (L 43523409) (L 41127225)) (H (L 40246257) (L 655514) (L 655514)) (H (L 229425) (L 655514) (L 655514))) (H (H (L 655514) (L 655514) (L 229425)) (H (L 41127225) (L 32769) (L 43523409)) (H (L 655514) (L 40246257) (L 655514)))) 842 1152 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece292 : Tally (H (L 360529) (L 360529) (L 360529)) 554 1152 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece293 : Tally (H (H (L 655514) (L 229425) (L 655514)) (H (L 32769) (L 31042289) (L 655514)) (H (H (L 4097649) (L 655515) (L 655514)) (L 655514) (L 655514))) 1130 2304 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece294 : Tally (H (H (L 655514) (L 655514) (H (L 655514) (L 4097649) (L 655515))) (H (L 655514) (L 655514) (L 229425)) (H (L 655514) (L 32769) (L 31042289))) 2282 2304 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s36 : Tally s36 74 96 75 :=
  (tally_three (a:=74) (s:=96) piece285 (tally_three (a:=170) (s:=288) piece286 piece287 piece288) (tally_two (a:=266) (s:=288) (tally_two (a:=266) (s:=576) (tally_two (a:=266) (s:=1152) piece289 piece290) piece291) (tally_two (a:=554) (s:=576) piece292 (tally_two (a:=1130) (s:=1152) piece293 piece294))))

private theorem piece295 : Tally (L 33819529) 26 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece296 : Tally (T (H (L 6554721) (T (H (L 589962) (L 23039393) (L 819394)) (H (L 819394) (L 589962) (L 23039393))) (L 77698386)) (H (L 70828929) (L 6554721) (T (H (L 23039393) (L 819394) (L 589962)) (H (L 589962) (L 23039393) (L 819394))))) 314 3456 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece297 : Tally (T (H (T (H (L 9701689) (L 819394) (L 589962)) (H (L 589962) (L 9701689) (L 819394))) (L 44378697) (L 6554721)) (H (L 6554721) (T (H (L 819394) (L 589962) (L 9701689)) (H (L 9701689) (L 819394) (L 589962))) (L 44378697))) 2042 3456 14 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece298 : Tally (T (H (L 69059025) (L 6554721) (T (H (L 589962) (L 9701689) (L 819394)) (H (L 819394) (L 589962) (L 9701689)))) (H (T (H (L 819394) (L 589962) (L 47943073)) (H (L 47943073) (L 819394) (L 589962))) (L 17174618) (L 6554721))) 1178 3456 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece299 : Tally (T (H (L 6554721) (L 75009169) (L 17174618)) (H (L 17174618) (L 6554721) (T (H (L 819394) (L 589962) (L 9701689)) (H (L 9701689) (L 819394) (L 589962))))) 2906 3456 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece300 : Tally (T (H (L 68370729) (L 5014161) (T (H (L 18026793) (L 18223449) (L 2851505)) (H (L 2851505) (L 18026793) (L 18223449)))) (H (T (H (L 2851505) (L 18026793) (L 18223449)) (H (L 18223449) (L 2851505) (L 18026793))) (L 2654850) (L 5014161))) 602 3456 15 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece301 : Tally (T (H (L 5014161) (L 44502379) (L 2654850)) (H (L 72434953) (L 5014161) (L 44502379))) 2330 3456 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece302 : Tally (T (T (H (T (L 82562737) (L 83808225)) (L 74008201) (L 5014161)) (L 65670177)) (T (H (L 70501169) (L 5014161) (T (L 37823497) (H (L 18026793) (L 18223449) (L 2851505)))) (L 37823497))) 1466 1728 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece303 : Tally (H (T (H (L 655514) (L 10619417) (L 77580785)) (H (L 70649393) (L 655514) (L 10619417))) (T (H (L 655514) (L 655514) (L 32769)) (H (L 32769) (L 655514) (L 655514))) (L 59881745)) 122 1152 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece304 : Tally (H (L 56800801) (T (H (L 10619417) (L 655514) (L 655514)) (H (L 655514) (L 10619417) (L 655514))) (T (H (L 655514) (L 32769) (L 42641569)) (H (L 42641569) (L 655514) (L 32769)))) 698 1152 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece305 : Tally (T (H (L 61913857) (H (L 655514) (L 10619417) (L 655514)) (L 65879753)) (H (H (L 229425) (L 43985385) (L 655514)) (H (L 70992809) (L 655514) (L 32769)) (H (L 655514) (L 655514) (L 10619417)))) 410 1152 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece306 : Tally (T (H (L 62536601) (L 64372057) (H (L 655514) (L 32769) (L 655514))) (H (H (L 32769) (L 655514) (L 655514)) (H (L 10619417) (L 655514) (L 655514)) (H (L 229425) (L 43985385) (L 82234977)))) 986 1152 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece307 : Tally (H (L 1769897) (L 1999329) (L 1868225)) 218 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s37 : Tally s37 26 96 120 :=
  (tally_three (a:=26) (s:=96) (tally_three (a:=26) (s:=288) piece295 (tally_two (a:=314) (s:=864) (tally_two (a:=314) (s:=1728) piece296 piece297) (tally_two (a:=1178) (s:=1728) piece298 piece299)) (tally_two (a:=602) (s:=864) (tally_two (a:=602) (s:=1728) piece300 piece301) piece302)) (tally_two (a:=122) (s:=288) (tally_two (a:=122) (s:=576) piece303 piece304) (tally_two (a:=410) (s:=576) piece305 piece306)) piece307)

theorem tally_s38 : Tally s38 58 96 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece308 : Tally (H (T (T (L 55817521) (L 19274001)) (T (L 19274001) (L 19274001))) (L 4457529) (L 34316465)) 90 288 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece309 : Tally (L 12323769) 186 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece310 : Tally (L 51917177) 474 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece311 : Tally (T (T (H (T (H (L 3244817) (L 884946) (L 23238178)) (H (L 23238178) (L 3244817) (L 884946))) (L 17241394) (L 294977)) (H (L 294977) (T (H (L 884946) (L 23238178) (L 3244817)) (H (L 3244817) (L 884946) (L 23238178))) (L 17241394))) (L 59980075)) 762 1728 14 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece312 : Tally (T (T (H (L 294977) (L 8555089) (L 41592737)) (H (L 41592737) (L 294977) (L 8555089))) (T (H (L 8555089) (H (L 6817401) (L 884946) (L 884946)) (L 294977)) (H (L 294977) (L 8555089) (L 17256050)))) 1626 1728 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece313 : Tally (L 1933777) 282 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece314 : Tally (L 1704377) 570 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece315 : Tally (T (T (H (L 524409) (L 73796234) (L 163873)) (L 65224233)) (T (H (L 1343812) (L 163873) (L 524409)) (H (L 524409) (L 1343812) (L 163873)))) 858 1728 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece316 : Tally (T (T (H (L 163873) (L 524409) (L 1343812)) (H (L 1343812) (L 163873) (L 524409))) (T (H (L 524409) (L 17241394) (L 163873)) (H (L 163873) (L 524409) (L 17241394)))) 1722 1728 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s39 : Tally s39 90 96 47 :=
  (tally_three (a:=90) (s:=96) piece308 (tally_three (a:=186) (s:=288) piece309 piece310 (tally_two (a:=762) (s:=864) piece311 piece312)) (tally_three (a:=282) (s:=288) piece313 piece314 (tally_two (a:=858) (s:=864) piece315 piece316)))

#print axioms tally_s39

end CollatzConjecture.TriplingJoint214PartialCountBinder
