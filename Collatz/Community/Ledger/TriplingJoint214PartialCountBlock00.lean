import Collatz.Community.Ledger.TriplingJoint214PartialCountTools

namespace CollatzConjecture.TriplingJoint214PartialCountBinder
open TriplingProfile214 TriplingJoint214PartialRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem piece0 : Tally (H (L 4457529) (L 14684633) (L 52244937)) 0 288 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece1 : Tally (T (H (L 426081) (L 42903777) (L 77474673)) (H (L 70621961) (L 426081) (L 42903777))) 96 3456 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece2 : Tally (T (H (T (H (L 3244817) (L 884946) (L 47852954)) (H (L 47852954) (L 3244817) (L 884946))) (T (H (L 884946) (L 6817401) (L 884946)) (L 84594850)) (L 294977)) (H (L 294977) (H (L 31301074) (L 85885202) (L 31301074)) (L 31301074))) 1248 3456 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece3 : Tally (L 15306385) 2400 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece4 : Tally (H (L 15306385) (T (H (L 4752513) (L 74270409) (L 426081)) (L 37561290)) (T (L 37561290) (L 67059689))) 672 1152 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece5 : Tally (H (T (H (L 28252906) (L 73549337) (H (L 28252906) (L 28252906) (L 86102546))) (L 64929249)) (L 58139265) (T (H (L 426081) (L 44706457) (L 42474777)) (H (L 42474777) (L 426081) (L 44706457)))) 384 1152 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece6 : Tally (T (H (H (L 5473586) (T (L 86823617) (H (L 5473586) (L 5276930) (L 5473586))) (L 5473586)) (L 426081) (L 4752513)) (H (L 4752513) (H (L 5473586) (L 5473586) (T (L 87610241) (H (L 5276930) (L 5473586) (L 5473586)))) (L 426081))) 960 3456 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece7 : Tally (T (H (L 294977) (L 5473586) (L 5473587)) (H (L 5473587) (L 294977) (L 5473586))) 2112 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece8 : Tally (L 15306385) 3264 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece9 : Tally (L 1704377) 192 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece10 : Tally (T (T (H (L 68239626) (L 163873) (L 13370770)) (H (L 13370770) (L 75598474) (L 163873))) (T (L 63585434) (H (L 17074826) (L 163873) (L 30952825)))) 480 1728 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece11 : Tally (T (T (H (L 13370770) (L 17074826) (L 163873)) (H (L 163873) (L 13370770) (L 17074826))) (T (H (L 70370065) (L 163873) (L 13370770)) (H (L 13370770) (L 17074826) (L 163873)))) 1344 1728 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece12 : Tally (L 1933777) 768 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s0 : Tally s0 0 96 47 :=
  (tally_three (a:=0) (s:=96) piece0 (tally_two (a:=96) (s:=288) (tally_two (a:=96) (s:=576) (tally_three (a:=96) (s:=1152) piece1 piece2 piece3) piece4) (tally_two (a:=384) (s:=576) piece5 (tally_three (a:=960) (s:=1152) piece6 piece7 piece8))) (tally_three (a:=192) (s:=288) piece9 (tally_two (a:=480) (s:=864) piece10 piece11) piece12))

private theorem piece13 : Tally (H (T (T (T (H (L 67682433) (L 73319906) (L 163873)) (H (L 163873) (L 524409) (L 79568002))) (L 58669033)) (T (L 57161337) (T (H (L 70173409) (L 74860377) (L 163873)) (H (L 163873) (L 77187473) (L 17074826))))) (L 1933777) (L 1704377)) 48 288 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece14 : Tally (H (T (T (L 55948625) (L 58890033)) (T (L 57390769) (L 60471713))) (L 4457529) (L 14684633)) 144 288 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece15 : Tally (H (L 56243609) (T (H (L 426081) (L 43854281) (L 78236306)) (H (L 71648329) (L 426081) (L 43854281))) (L 60209505)) 240 1152 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece16 : Tally (T (H (L 294977) (T (H (L 884946) (L 87544693) (L 3244817)) (L 84529299)) (L 77908545)) (H (L 71222241) (L 294977) (T (L 46443585) (H (L 884946) (L 88101882) (L 3244817))))) 816 3456 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece17 : Tally (L 59062345) 1968 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece18 : Tally (T (H (L 40210457) (L 75220913) (L 426081)) (H (L 426081) (L 40210457) (L 82038321))) 3120 3456 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece19 : Tally (T (H (T (H (L 38249585) (L 43362642) (L 426081)) (H (L 426081) (L 38249585) (L 43362642))) (L 58335809) (L 15306385)) (H (L 15306385) (L 59553985) (T (H (L 294977) (L 75483122) (L 79433713)) (L 67453001)))) 528 576 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s1 : Tally s1 48 96 39 :=
  (tally_three (a:=48) (s:=96) piece13 piece14 (tally_two (a:=240) (s:=288) (tally_two (a:=240) (s:=576) piece15 (tally_three (a:=816) (s:=1152) piece16 piece17 piece18)) piece19))

theorem tally_s2 : Tally s2 16 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s3 : Tally s3 64 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s4 : Tally s4 112 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece20 : Tally (H (T (L 61586097) (H (L 2294314) (L 32769) (L 2294314))) (T (H (L 2294314) (L 2294314) (L 229425)) (L 37699193)) (L 59619537)) 32 1152 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece21 : Tally (T (H (H (L 16155922) (L 73666529) (L 40830249)) (H (L 16155922) (L 229425) (L 16155922)) (H (L 32769) (L 16155922) (L 16155922))) (H (H (L 69583442) (L 2294314) (L 32769)) (H (L 40830249) (L 75745329) (L 80006209)) (H (L 72992145) (L 2294314) (L 229425)))) 608 1152 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece22 : Tally (H (L 56407489) (T (H (L 2294314) (L 2294314) (L 8652857)) (H (L 8652857) (L 2294314) (L 2294314))) (T (H (L 32769) (L 11012729) (L 8882289)) (H (L 8882289) (L 32769) (L 11012729)))) 320 1152 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece23 : Tally (H (H (L 4916034) (L 32769) (L 4916034)) (H (L 4916034) (H (T (L 47131882) (L 47131882)) (L 4916035) (L 4916034)) (L 4916034)) (H (L 4916034) (L 229425) (L 4916034))) 896 2304 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece24 : Tally (H (H (L 229425) (L 4916034) (L 4916034)) (H (L 4916034) (L 76007537) (L 32769)) (H (L 4916034) (L 4916034) (L 82103874))) 2048 2304 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece25 : Tally (H (L 1999329) (L 1868225) (L 1769897)) 128 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece26 : Tally (H (L 27003777) (L 27003777) (L 27003777)) 224 2304 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece27 : Tally (H (H (L 69222905) (L 43788731) (T (L 31399401) (H (L 9505037) (L 88036329) (L 89085162)))) (H (L 70730601) (L 9078945) (L 79760747)) (H (T (L 31399401) (H (L 721065) (L 87862929) (L 458938))) (T (H (L 47361314) (L 589962) (L 47361314)) (L 31399401)) (L 81406793))) 1376 2304 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece28 : Tally (H (L 68764045) (T (H (L 589962) (L 48508473) (L 819394)) (H (L 819394) (L 589962) (L 48508473))) (L 45664825)) 800 6912 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece29 : Tally (L 64175401) 3104 6912 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece30 : Tally (H (L 9078945) (T (H (L 2851505) (L 23303730) (T (L 89839010) (H (L 37705473) (L 3670907) (L 3736459)))) (H (L 87118603) (L 2851505) (L 23303730))) (L 45665601)) 5408 6912 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece31 : Tally (H (T (H (T (H (L 3670907) (L 3736459) (L 91641689)) (L 89951594)) (L 2851505) (L 23303730)) (H (L 23303730) (T (H (L 3736459) (L 91346706) (L 3670907)) (L 33070978)) (L 2851505))) (L 2654850) (L 9078945)) 1952 6912 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece32 : Tally (H (T (L 33070978) (H (L 3933113) (L 3867561) (L 3802010))) (L 87380809) (L 6194658)) 4256 41472 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece33 : Tally (H (T (H (L 4391977) (T (H (L 11635473) (L 11569921) (L 11504372)) (L 50278377)) (T (L 50278377) (H (L 18354553) (L 92919954) (L 18420105)))) (L 33070978)) (L 819394) (L 589962)) 18080 41472 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece34 : Tally (H (L 458938) (L 721065) (L 88954058)) 31904 41472 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece35 : Tally (H (L 46270465) (L 84070434) (L 46270465)) 11168 13824 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece36 : Tally (H (L 73156027) (L 43788731) (L 81939994)) 6560 6912 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece37 : Tally (H (L 36905769) (L 64044297) (L 36905769)) 512 2304 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece38 : Tally (H (L 69452337) (T (L 46173777) (L 84608097)) (T (H (L 589962) (L 48731570) (L 48731570)) (L 46173777))) 1664 6912 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece39 : Tally (H (T (L 82684041) (H (T (H (L 49491753) (L 49950618) (L 49518273)) (H (L 49518273) (L 49491753) (L 49950618))) (L 32218801) (L 88691849))) (L 75679779) (T (H (L 23107074) (L 9505037) (L 23107074)) (H (L 23107074) (L 23107074) (L 89150713)))) 3968 6912 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece40 : Tally (H (L 2654850) (L 9078945) (T (H (L 2851505) (L 48901786) (L 48901787)) (L 85796129))) 6272 6912 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece41 : Tally (H (T (H (L 2654850) (L 9078945) (L 78006875)) (L 27892369)) (L 59477065) (T (H (T (H (L 721065) (L 87315258) (L 458938)) (L 27892369)) (L 75417569) (L 79383465)) (L 27892369))) 1088 1152 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s5 : Tally s5 32 96 147 :=
  (tally_three (a:=32) (s:=96) (tally_two (a:=32) (s:=288) (tally_two (a:=32) (s:=576) piece20 piece21) (tally_two (a:=320) (s:=576) piece22 (tally_two (a:=896) (s:=1152) piece23 piece24))) piece25 (tally_two (a:=224) (s:=288) (tally_two (a:=224) (s:=576) (tally_two (a:=224) (s:=1152) piece26 piece27) (tally_two (a:=800) (s:=1152) (tally_three (a:=800) (s:=2304) piece28 piece29 piece30) (tally_three (a:=1952) (s:=2304) piece31 (tally_two (a:=4256) (s:=6912) (tally_three (a:=4256) (s:=13824) piece32 piece33 piece34) piece35) piece36))) (tally_two (a:=512) (s:=576) (tally_two (a:=512) (s:=1152) piece37 (tally_three (a:=1664) (s:=2304) piece38 piece39 piece40)) piece41)))

private theorem piece42 : Tally (H (L 24809009) (L 24809009) (L 24809009)) 80 576 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece43 : Tally (T (H (L 25827481) (L 25827481) (L 25827481)) (H (L 57248689) (T (H (L 69845649) (T (H (L 47062673) (L 589962) (L 31206849)) (H (L 31206849) (L 47062673) (L 589962))) (L 78760723)) (L 37588537)) (T (L 37588537) (H (L 9078945) (L 31214033) (L 82169425))))) 368 576 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece44 : Tally (H (T (H (L 67911865) (L 2294314) (H (T (L 46443585) (L 87951137)) (L 2294315) (L 2294314))) (L 64634265)) (T (H (L 32769) (L 73942649) (L 78170754)) (H (L 2294314) (L 32769) (L 2294314))) (L 59908769)) 176 1152 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece45 : Tally (T (H (H (L 229425) (L 29170634) (L 40904441)) (H (L 29170634) (L 29170634) (L 32769)) (H (L 20713410) (L 20713410) (L 44214818))) (H (H (L 20713410) (L 44214818) (L 20713410)) (H (L 40904441) (L 229425) (L 2294314)) (H (L 32769) (L 2294314) (L 2294314)))) 752 1152 16 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece46 : Tally (H (T (H (L 2294314) (L 2294314) (L 32769)) (H (L 32769) (L 2294314) (L 2294314))) (L 58275721) (T (H (L 9013393) (L 2294314) (L 30543689)) (H (L 30543689) (L 9013393) (L 81661890)))) 464 1152 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece47 : Tally (T (H (L 27367953) (L 27367953) (L 27367953)) (H (H (L 2294314) (L 32769) (L 2294314)) (H (L 71418897) (L 30543689) (L 80399522)) (H (L 73254353) (L 229425) (L 2294314)))) 1040 1152 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece48 : Tally (H (L 1769897) (L 1999329) (L 1868225)) 272 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s6 : Tally s6 80 96 63 :=
  (tally_three (a:=80) (s:=96) (tally_two (a:=80) (s:=288) piece42 piece43) (tally_two (a:=176) (s:=288) (tally_two (a:=176) (s:=576) piece44 piece45) (tally_two (a:=464) (s:=576) piece46 piece47)) piece48)

private theorem piece49 : Tally (H (L 24284033) (L 24284033) (L 24284033)) 8 288 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece50 : Tally (H (H (L 229425) (L 42969329) (L 40543906)) (H (L 39658953) (L 2195986) (L 32769)) (H (L 9013393) (L 76302521) (H (L 2195986) (T (L 87249705) (L 88448820)) (L 2195987)))) 104 2304 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece51 : Tally (H (H (L 38675673) (L 8652857) (L 9013393)) (H (L 40543906) (L 229425) (L 42969329)) (H (L 32769) (L 39658953) (L 8882289))) 1256 2304 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece52 : Tally (H (T (H (L 32769) (L 2195986) (L 2195986)) (L 65125905)) (T (L 63323225) (H (L 229425) (L 2195986) (L 2195986))) (L 60766697)) 680 1152 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece53 : Tally (H (T (H (L 8652857) (L 73568081) (L 29623849)) (H (L 29623849) (L 8652857) (L 9013393))) (T (H (L 8882289) (L 32769) (L 11012729)) (H (L 11012729) (L 8882289) (L 32769))) (L 60400305)) 392 1152 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece54 : Tally (T (H (L 62471049) (H (L 32769) (L 2195986) (L 2195986)) (H (L 72198161) (L 9013399) (L 2195986))) (H (H (L 9013399) (L 29623849) (L 8652857)) (L 65289785) (H (L 8882289) (L 32769) (L 11012729)))) 968 1152 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece55 : Tally (H (L 1868225) (L 1769897) (L 1999329)) 200 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s7 : Tally s7 8 96 34 :=
  (tally_three (a:=8) (s:=96) piece49 (tally_two (a:=104) (s:=288) (tally_two (a:=104) (s:=576) (tally_two (a:=104) (s:=1152) piece50 piece51) piece52) (tally_two (a:=392) (s:=576) piece53 piece54)) piece55)

private theorem piece56 : Tally (H (L 1769897) (L 1999329) (L 1868225)) 56 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece57 : Tally (H (L 24907321) (L 24907321) (L 24907321)) 152 576 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece58 : Tally (H (H (L 15863578) (L 73647665) (L 45624185)) (H (L 29037621) (T (H (L 22812090) (L 31956593) (L 22812091)) (H (L 22812091) (L 22812090) (L 31956593))) (T (H (L 32448233) (L 32841545) (L 32677665)) (H (L 32677665) (L 32448233) (L 32841545)))) (L 36512457)) 440 2304 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece59 : Tally (H (H (H (L 11110649) (L 9505037) (L 86004217)) (L 74139305) (L 78432963)) (L 15863581) (L 27957922)) 1592 2304 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece60 : Tally (T (H (T (L 82497185) (L 27957922)) (L 29037621) (T (H (L 86659739) (L 589962) (L 88331313)) (L 27957922))) (H (T (H (L 31956593) (L 819394) (L 589962)) (L 84135987)) (T (L 83167001) (H (L 32448233) (L 32841545) (L 32677665))) (L 29037621))) 1016 3456 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece61 : Tally (T (H (L 9078945) (H (L 15863578) (L 2851505) (L 15863578)) (L 15863578)) (H (L 72271073) (L 9078945) (L 45624185))) 2168 3456 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece62 : Tally (L 36512457) 3320 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece63 : Tally (H (L 53359321) (T (T (L 62274396) (H (L 41101099) (L 2195986) (L 80202865))) (T (H (L 2195986) (L 41101099) (L 2195986)) (L 66692097))) (L 55424209)) 248 576 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece64 : Tally (H (H (L 2195986) (L 2195986) (L 229425)) (H (L 8882289) (L 32769) (L 11012729)) (H (L 38675673) (L 8652857) (L 9013393))) 536 2304 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece65 : Tally (H (H (H (L 2195987) (L 2195986) (T (L 48439092) (L 48439092))) (L 2195986) (L 2195986)) (H (L 229425) (L 2195986) (L 2195986)) (H (L 2195986) (L 2195986) (L 32769))) 1688 2304 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece66 : Tally (T (H (L 27433505) (L 27433505) (L 27433505)) (H (H (L 2195986) (L 229425) (L 2195986)) (H (L 32769) (L 11012729) (L 8882289)) (H (L 8652857) (L 2195986) (L 2195986)))) 1112 1152 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s8 : Tally s8 56 96 42 :=
  (tally_three (a:=56) (s:=96) piece56 (tally_two (a:=152) (s:=288) piece57 (tally_two (a:=440) (s:=576) (tally_two (a:=440) (s:=1152) piece58 piece59) (tally_three (a:=1016) (s:=1152) piece60 piece61 piece62))) (tally_two (a:=248) (s:=288) piece63 (tally_two (a:=536) (s:=576) (tally_two (a:=536) (s:=1152) piece64 piece65) piece66)))

private theorem piece67 : Tally (L 33792049) 24 864 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece68 : Tally (T (T (T (L 5276934) (L 64732593)) (T (H (L 426081) (L 44306457) (L 41986049)) (H (L 41986049) (L 426081) (L 44306457)))) (T (T (H (L 4752513) (L 43657625) (L 426081)) (L 37495737)) (T (L 37495737) (H (L 4752513) (L 43657625) (L 426081))))) 312 864 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece69 : Tally (T (L 53916513) (T (L 36151921) (L 36151921))) 600 864 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece70 : Tally (H (L 1933777) (L 1704377) (T (L 54272297) (T (T (H (L 163873) (L 10689561) (L 45722513)) (L 65814201)) (T (H (L 10689561) (L 75352017) (L 163873)) (H (L 163873) (L 10689561) (L 45722513)))))) 120 288 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece71 : Tally (H (L 4457529) (L 14684633) (L 34447569)) 216 288 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s9 : Tally s9 24 96 16 :=
  (tally_three (a:=24) (s:=96) (tally_three (a:=24) (s:=288) piece67 piece68 piece69) piece70 piece71)

#print axioms tally_s9

end CollatzConjecture.TriplingJoint214PartialCountBinder
