import Collatz.Community.Ledger.Profile112FirstForms
namespace CollatzConjecture.Profile112FirstForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile112FirstForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d4 : Tree := (.fork (.fork (.fork (.fork (.done [874,714,284,451,868,788,84,345,396])
(.fork (.done [428,291,694,1039,940])
(.done [401,1021,814,620,546,306,389,480,542,826,103,720,25,878,877])))
(.done [874,284,594,620,311]))
(.done [874,714,284,387,826,103,445,311]))
(.fork (.fork (.fork (.fork (.done [874,284,387,392,611,311])
(.done [874,284,594,1008]))
(.fork (.done [391,972,451,77,1012,418,372])
(.done [150,102,827,979,316,481])))
(.fork (.done [874,284,23,1008])
(.done [874,284,23,1008,382,480,542,826,103,445,311])))
(.fork (.fork (.done [874,714,284,682,65,539,793,645,751,758,799,311])
(.done [391,89,767,815,997,311]))
(.fork (.done [676,116,843,280,745,791,382,396])
(.fork (.done [238,234])
(.done [391,972,594,620,414,311]))))))
private theorem test0d4 : verify pool buyer (upper buyer) 0 4 path0d4=true := by decide +kernel
theorem proof0d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^4) :=
  NativeUpperPathAPI.sound inv fund test0d4
private def path8d5 : Tree := (.fork (.fork (.done [936,365,903,935,397,388,343,243,156,218])
(.fork (.fork (.done [936,49])
(.done [936,1002,522,51,397,388,307,547]))
(.done [874,284,682,65,263,42,819,753,918,829])))
(.fork (.fork (.fork (.done [874,284,1009,838,229,396])
(.fork (.done [428,291,784,1039,368,904,641])
(.done [238,445])))
(.done [874,284,1009,838,229,396,812,1005,50]))
(.fork (.done [1024,299,551,233,311])
(.done [936,935,311]))))
private theorem test8d5 : verify pool buyer (upper buyer) 8 5 path8d5=true := by decide +kernel
theorem proof8d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 8 (2^5) :=
  NativeUpperPathAPI.sound inv fund test8d5
private def path24d5 : Tree := (.fork (.fork (.done [874,714,284,685,315,509,910,311])
(.done [126,700,843,838,229,662,470,51,711,311]))
(.fork (.fork (.fork (.fork (.done [874,714,284])
(.done [666,535,326,557,648,479]))
(.done [126,843,942,112,54,430,201,786]))
(.done [874,714,284,840,396,812,1005,711]))
(.done [874,714,284,840,396,933,51])))
private theorem test24d5 : verify pool buyer (upper buyer) 24 5 path24d5=true := by decide +kernel
theorem proof24d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 24 (2^5) :=
  NativeUpperPathAPI.sound inv fund test24d5
private def path4d3 : Tree := (.done [874,714,284])
private theorem test4d3 : verify pool buyer (upper buyer) 4 3 path4d3=true := by decide +kernel
theorem proof4d3 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4 (2^3) :=
  NativeUpperPathAPI.sound inv fund test4d3
private def path2d4 : Tree := (.fork (.fork (.done [1008,779,515])
(.fork (.fork (.done [620,918,829])
(.fork (.done [391,810,311])
(.fork (.done [620,51,250,782,397,205,960,496,192,885])
(.done [22,403,540]))))
(.fork (.fork (.done [126,815,938,564,222,652,855,479])
(.done [620,311]))
(.done [385,608,445]))))
(.fork (.fork (.done [22,232,550,822,825])
(.fork (.done [682,65,541,402,951,542,102,827,846,445])
(.done [620,635,581])))
(.fork (.fork (.done [620,1033,134,996,938,564,235,244,826,103,543,403,540,311])
(.done [709,240,177,311]))
(.fork (.done [22,311])
(.done [490,823,551,233,914,80])))))
private theorem test2d4 : verify pool buyer (upper buyer) 2 4 path2d4=true := by decide +kernel
theorem proof2d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2 (2^4) :=
  NativeUpperPathAPI.sound inv fund test2d4
private def path10d5 : Tree := (.fork (.fork (.done [936,935,397,810,354,993,215,311])
(.fork (.done [620,354,993,215,311])
(.fork (.fork (.fork (.fork (.done [936,935,397,779,892])
(.done [270,981,406,255,411,689,355]))
(.done [270,981,255,614,881,657]))
(.done [22,732,414]))
(.done [382,70,267,865]))))
(.fork (.fork (.done [1008,1010,779,515])
(.done [22]))
(.fork (.fork (.fork (.fork (.done [22,559,983,779,515])
(.done [620,177,765,62,862]))
(.done [22,979,1029,858,381,311]))
(.done [22]))
(.done [22,311]))))
private theorem test10d5 : verify pool buyer (upper buyer) 10 5 path10d5=true := by decide +kernel
theorem proof10d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 10 (2^5) :=
  NativeUpperPathAPI.sound inv fund test10d5
private def path26d5 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [22,921,957,859,923])
(.done [22,610,213,255]))
(.fork (.done [385,797,959,204,779,890,515])
(.done [22,416,691,389,205,958,311])))
(.fork (.done [22,610,213,255])
(.done [936,638,935,187,692,267])))
(.fork (.done [816,607,702,179,997,135,460,811,672,332,128,32,618])
(.done [1019,597,253,74,537,86,997,135,460,811,396,187,692,267])))
(.done [936,935,397,521]))
(.fork (.fork (.done [1008,810])
(.done [475,1019,283,938,1007,250,782,397,521]))
(.fork (.done [382,259,810,354,993,215,311])
(.fork (.done [337,114,15,810])
(.done [600,487,521])))))
private theorem test26d5 : verify pool buyer (upper buyer) 26 5 path26d5=true := by decide +kernel
theorem proof26d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 26 (2^5) :=
  NativeUpperPathAPI.sound inv fund test26d5
private def path6d5 : Tree := (.fork (.fork (.fork (.done [595,696,997,461,811,672,332,128,32,618])
(.fork (.fork (.done [260,293,478,407,988,654,311])
(.done [22,339,376,586,551,233,804,438,331,991,437,776,446,28]))
(.done [22,205,303,802,311])))
(.fork (.done [428,473,399,322,672,332,128,32,618])
(.fork (.done [22,424,657,436,560,989,311])
(.done [260,602,258,672,332,128,32,618]))))
(.fork (.fork (.fork (.done [595,696,938,564,672,332,128,32,618])
(.done [666,326,952,481,672,332,128,32,618]))
(.done [838,811,672,332,128,32,618]))
(.fork (.done [874,714,284,382,840,368,904,641,672,332,128,32,618])
(.done [874,714,284,382,840,322,672,332,128,32,618]))))
private theorem test6d5 : verify pool buyer (upper buyer) 6 5 path6d5=true := by decide +kernel
theorem proof6d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6 (2^5) :=
  NativeUpperPathAPI.sound inv fund test6d5
private def path22d5 : Tree := (.fork (.fork (.done [1008,1010,205,856,987])
(.fork (.done [22,541,402,826,103,445])
(.done [938,250,782,397,521,415,636])))
(.fork (.fork (.fork (.done [620,520,396])
(.done [401,1021,938,564,396]))
(.fork (.done [595,424,657,922,311])
(.fork (.done [1008,1010,382])
(.done [936,903,935,397,1030,799]))))
(.fork (.fork (.done [22,541,402,445])
(.fork (.done [22,541,402,948,754])
(.done [385,668,589,25,877])))
(.fork (.done [401,1021,938,564])
(.done [595,682,65,681,122])))))
private theorem test22d5 : verify pool buyer (upper buyer) 22 5 path22d5=true := by decide +kernel
theorem proof22d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 22 (2^5) :=
  NativeUpperPathAPI.sound inv fund test22d5
end CollatzConjecture.Profile112FirstForest

namespace CollatzConjecture.Profile112FirstForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile112FirstForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path14d4 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [297,622,0,642,571,159,1041,747,506,530,624,906,375,1022,79,844,997])
(.done [22,475,817,1016,423,452,435,997]))
(.done [270,981,588,340,286,83,481,396,180,167]))
(.fork (.done [126,108,815,997])
(.done [401,1021,997])))
(.done [22,541,402,184,953,589,877]))
(.done [595,696,997]))
private theorem test14d4 : verify pool buyer (upper buyer) 14 4 path14d4=true := by decide +kernel
theorem proof14d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 14 (2^4) :=
  NativeUpperPathAPI.sound inv fund test14d4
private def path1d7 : Tree := (.fork (.fork (.fork (.done [385,980,72,188,952,770,540,445,461])
(.fork (.done [11,620,928,311])
(.fork (.fork (.done [385,829,436,990,162,31,311])
(.done [451,382,810,304]))
(.done [451,521,311]))))
(.fork (.fork (.fork (.done [666,326,445,510,855,311])
(.done [666,326,445,461]))
(.fork (.done [238,234,228,395,304])
(.done [238,234,228,395,311])))
(.fork (.fork (.done [23,838,304])
(.done [666,326,1036,135]))
(.done [666,326,445,461]))))
(.fork (.fork (.done [11,620,461,994,276,311])
(.fork (.done [11,22,123,311])
(.done [385,445,311])))
(.done [11,620,461])))
private theorem test1d7 : verify pool buyer (upper buyer) 1 7 path1d7=true := by decide +kernel
theorem proof1d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1 (2^7) :=
  NativeUpperPathAPI.sound inv fund test1d7
private def path65d7 : Tree := (.fork (.fork (.done [385,953,189,73,981,138,877,311])
(.done [11,22,311]))
(.done [11,22,445,461]))
private theorem test65d7 : verify pool buyer (upper buyer) 65 7 path65d7=true := by decide +kernel
theorem proof65d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 65 (2^7) :=
  NativeUpperPathAPI.sound inv fund test65d7
private def path33d6 : Tree := (.fork (.fork (.fork (.done [451,382,672,332,128,618,320,56,311])
(.done [451,526,969,368,320,56,311]))
(.done [451,382,779,965]))
(.fork (.fork (.fork (.done [451,382,779,578,965])
(.done [451,382,521]))
(.done [451,382,17,763,99,897]))
(.fork (.done [238,234,396,13,939,997])
(.done [238,234,594,620,266,13,939,997]))))
private theorem test33d6 : verify pool buyer (upper buyer) 33 6 path33d6=true := by decide +kernel
theorem proof33d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 33 (2^6) :=
  NativeUpperPathAPI.sound inv fund test33d6
private def path17d6 : Tree := (.fork (.fork (.fork (.done [666,326])
(.done [11,127,528,620]))
(.done [666,326,255,829,29,67,992,355]))
(.fork (.fork (.fork (.done [11,620,736,585,308,367,368,29,67,707,356])
(.done [11,620,267,739,368,29,67,707,356]))
(.done [11,127,528,620,433,739,368,29,67,992,355]))
(.fork (.fork (.fork (.done [428,532,368,29,67,992,355])
(.fork (.done [428,940,780,899])
(.done [428,940,4,148,460])))
(.done [666,326,543,718,381,311]))
(.fork (.done [428,532,368,29,67,992,355])
(.done [428,940,29,67,707,356])))))
private theorem test17d6 : verify pool buyer (upper buyer) 17 6 path17d6=true := by decide +kernel
theorem proof17d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 17 (2^6) :=
  NativeUpperPathAPI.sound inv fund test17d6
private def path49d7 : Tree := (.fork (.fork (.done [11,843,482,620,49,898,781,320,467,361,707,356])
(.fork (.done [451,1009,620,510,140,855,991,437])
(.fork (.done [428,448,370,505,828,707,356])
(.fork (.done [385,481,779,707,356])
(.done [175,152,574,311])))))
(.fork (.done [11,843,482,620,510,140,855,991,437])
(.fork (.done [11,843,482,22,510,140,855,67,707,356])
(.fork (.done [270,981,445,478,613,381,311])
(.done [11,843,482,22,610,393,379])))))
private theorem test49d7 : verify pool buyer (upper buyer) 49 7 path49d7=true := by decide +kernel
theorem proof49d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 49 (2^7) :=
  NativeUpperPathAPI.sound inv fund test49d7
private def path113d8 : Tree := (.fork (.fork (.done [11,620,798,613,561,437])
(.fork (.done [11,620,798,613,437])
(.fork (.done [11,620,780,899])
(.fork (.done [11,22,123,751])
(.done [11,519,1001,414])))))
(.fork (.fork (.fork (.done [11,620,619,311])
(.done [11,22,424,90,437]))
(.done [11,22,836,927,412]))
(.done [11,620,478,756,437])))
private theorem test113d8 : verify pool buyer (upper buyer) 113 8 path113d8=true := by decide +kernel
theorem proof113d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 113 (2^8) :=
  NativeUpperPathAPI.sound inv fund test113d8
private def path241d8 : Tree := (.fork (.fork (.fork (.fork (.done [936,935,397,779,500,217,58])
(.done [383,182,320,467,311]))
(.fork (.fork (.done [385,877,382,521])
(.done [385,877,382,779,500,217,58]))
(.fork (.fork (.done [383,828,545,802,311])
(.done [480,542,311]))
(.done [385,877,182,619,207,925,111,60,895,707,356]))))
(.fork (.done [779,500,217,58])
(.fork (.done [936,485,471,692,898,781,619,311])
(.done [11,22,828,311]))))
(.done [11,22,928]))
private theorem test241d8 : verify pool buyer (upper buyer) 241 8 path241d8=true := by decide +kernel
theorem proof241d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 241 (2^8) :=
  NativeUpperPathAPI.sound inv fund test241d8
private def path9d7 : Tree := (.fork (.fork (.fork (.done [451,382,779,500,808,58])
(.fork (.done [666,326,829,436,311])
(.fork (.done [428,940,601,619,925,217,58])
(.done [451,382,288]))))
(.fork (.fork (.done [666,326,829,478,756,215,923])
(.done [814,713,29,215,923]))
(.done [666,326,23,320,992,355])))
(.done [666,326,829,478,756,381,311]))
private theorem test9d7 : verify pool buyer (upper buyer) 9 7 path9d7=true := by decide +kernel
theorem proof9d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 9 (2^7) :=
  NativeUpperPathAPI.sound inv fund test9d7
private def path73d7 : Tree := (.fork (.fork (.fork (.fork (.done [874,714,284,29,67,707,356])
(.done [874,714,284,29,67,887,47,311]))
(.fork (.done [874,714,284,143,888,274,860,311])
(.done [666,326,23,984,774,631,311])))
(.fork (.done [666,326,23,29,67,707,356])
(.done [666,326,202,38,476,768,101,349,185,41,718,631,829,478,756,381,311])))
(.fork (.fork (.fork (.done [814,713,29,67,311])
(.done [428,369,228]))
(.done [814,713,620,730,105,354,993,215,311]))
(.fork (.fork (.done [874,714,284,595,696,997,478,756,381,311])
(.fork (.done [385,629,772,184,771,130,877,215,311])
(.done [666,326,541,402,130,351,955,445,436,311])))
(.fork (.done [666,326,378,301,829,436,311])
(.done [451,382,480,492,718,437,354,993,215,311])))))
private theorem test73d7 : verify pool buyer (upper buyer) 73 7 path73d7=true := by decide +kernel
theorem proof73d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 73 (2^7) :=
  NativeUpperPathAPI.sound inv fund test73d7
private def path41d7 : Tree := (.fork (.fork (.fork (.done [620,520,619,33,129])
(.done [838,304]))
(.fork (.done [874,714,284,521,36,34])
(.done [874,714,284,320,311])))
(.fork (.fork (.fork (.done [666,326,152,574,311])
(.done [666,326,29,8,155]))
(.done [620,999,660]))
(.done [874,714,284,619,33,129])))
private theorem test41d7 : verify pool buyer (upper buyer) 41 7 path41d7=true := by decide +kernel
theorem proof41d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 41 (2^7) :=
  NativeUpperPathAPI.sound inv fund test41d7
end CollatzConjecture.Profile112FirstForest

namespace CollatzConjecture.Profile112FirstForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile112FirstForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path105d7 : Tree := (.fork (.fork (.done [874,714,284,29,311])
(.fork (.fork (.done [666,326,202,38,770,269,329,119,917,797,829,311])
(.done [666,326,23,619,513,129,311]))
(.done [666,326,202,38,311])))
(.fork (.fork (.done [874,714,284,29,311])
(.fork (.done [666,326,594,22,445,436,990,688,410,381])
(.done [391,480,717,82,287,341,208,651,543,718,445,461,661])))
(.fork (.done [428,841,659,311])
(.done [428,369,738,621,838,728,304]))))
private theorem test105d7 : verify pool buyer (upper buyer) 105 7 path105d7=true := by decide +kernel
theorem proof105d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 105 (2^7) :=
  NativeUpperPathAPI.sound inv fund test105d7
private def path25d6 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [874,714,284,228,164,727])
(.done [874,714,284,396,525,354,993]))
(.fork (.done [874,714,284,29,311])
(.done [874,714,284,205,381,311])))
(.done [874,714,53,236,909,39,203,378,25,878,877,354,993,560,960,381,311]))
(.done [874,714,284,521,354,633,311]))
(.done [451,382,152,574,311]))
(.fork (.fork (.fork (.done [945,205,479,436,990,688,410,561,311])
(.done [451,743,1011,1009,620,148,517]))
(.done [945,382,396,812,692,363,580,335,730,661,436,688,410,561,311]))
(.fork (.done [7,647,821,946,23,620,730,661,436,990,688,410,561,311])
(.done [451,96,867,440,144,382,152,574,311]))))
private theorem test25d6 : verify pool buyer (upper buyer) 25 6 path25d6=true := by decide +kernel
theorem proof25d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 25 (2^6) :=
  NativeUpperPathAPI.sound inv fund test25d6
private def path57d7 : Tree := (.fork (.fork (.done [874,284,29,992,355])
(.fork (.done [874,714,284,205,381,311])
(.done [385,131,139,21,404,992,355])))
(.done [451,278,19,743,1011,1009,620,730,661]))
private theorem test57d7 : verify pool buyer (upper buyer) 57 7 path57d7=true := by decide +kernel
theorem proof57d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 57 (2^7) :=
  NativeUpperPathAPI.sound inv fund test57d7
private def path121d8 : Tree := (.fork (.fork (.fork (.done [11,709,1037,510,855,67,358,2,962,992,355])
(.done [428,532,368,730,661]))
(.fork (.done [385,983,896,98])
(.fork (.done [451,382,807,427])
(.done [385,542,25,878,877,883,561,311]))))
(.fork (.fork (.done [451,382,93])
(.done [451,382,93,413,926,305]))
(.fork (.done [451,382,480,403,540,561,311])
(.fork (.fork (.done [270,188,191,403,540,256,121,214,992,355])
(.done [451,382,205,437]))
(.done [451,382,93])))))
private theorem test121d8 : verify pool buyer (upper buyer) 121 8 path121d8=true := by decide +kernel
theorem proof121d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 121 (2^8) :=
  NativeUpperPathAPI.sound inv fund test121d8
private def path249d8 : Tree := (.fork (.fork (.fork (.fork (.done [451,382,836,136,149,1035])
(.fork (.done [451,486,640,765])
(.done [451,382,836,136,149,478,246,220,855,560,689,991,437])))
(.fork (.done [451,382,755,977,883,438,991,437])
(.done [451,382,755,977,56,359,992,355])))
(.done [451,743,1011,1009,620,928]))
(.fork (.fork (.fork (.done [126,620,69,966])
(.fork (.done [451,382,396,462,169])
(.done [874,284,29,33,129])))
(.fork (.fork (.done [428,741,614,657])
(.fork (.done [451,382,396,462])
(.done [434,29,992,355])))
(.done [451,382,205,576,689,991,437])))
(.fork (.done [434,390,11,620,69,966])
(.done [874,284,29,560,411,689,991,437]))))
private theorem test249d8 : verify pool buyer (upper buyer) 249 8 path249d8=true := by decide +kernel
theorem proof249d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 249 (2^8) :=
  NativeUpperPathAPI.sound inv fund test249d8
private def path5d5 : Tree := (.fork (.fork (.fork (.done [480,718,829,311])
(.fork (.done [874,714,284,659,2,962,992,355])
(.fork (.done [270,626,403,540,829,311])
(.done [519,414,311]))))
(.fork (.done [270,718,829])
(.done [270,626,952,403,540,829])))
(.fork (.fork (.fork (.done [457,797,25,878,877])
(.done [566,489,480,403,540,311]))
(.fork (.done [874,714,284,339,704,795,443,910,974,912,553,454,555,719,542,379,829,311])
(.done [874,714,284,320,2,962,923])))
(.fork (.fork (.done [11,1014,529,480,953,589,25,878,877])
(.fork (.done [945,605,675,569,480,953,589,379,829])
(.done [480,953,589,25,878,877])))
(.fork (.done [936,365,935,397,521,311])
(.fork (.done [666,326,311])
(.done [451,971,295,125,521,1036]))))))
private theorem test5d5 : verify pool buyer (upper buyer) 5 5 path5d5=true := by decide +kernel
theorem proof5d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5 (2^5) :=
  NativeUpperPathAPI.sound inv fund test5d5
private def path21d5 : Tree := (.fork (.fork (.done [874,714,284,490,823,551,233,543,718,829,311])
(.fork (.fork (.fork (.fork (.done [1008,480,829,311])
(.done [451]))
(.done [1008,480,445,311]))
(.fork (.done [936,267,106,265,465])
(.done [1008,591,849,211,494,445,311])))
(.done [1008,490,823,551,233])))
(.fork (.fork (.done [874,714,284,593,543,481,521])
(.fork (.done [874,714,284,593,850,829,311])
(.done [519,581,320,992,355])))
(.fork (.done [874,714,284,480,718,829,311])
(.fork (.done [874,714,284,521])
(.done [874,714,284,1030,831,479])))))
private theorem test21d5 : verify pool buyer (upper buyer) 21 5 path21d5=true := by decide +kernel
theorem proof21d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 21 (2^5) :=
  NativeUpperPathAPI.sound inv fund test21d5
private def path13d5 : Tree := (.fork (.fork (.fork (.done [666,326,205,802,311])
(.fork (.done [480,147,171,83,196,952,403,540])
(.done [620])))
(.fork (.fork (.done [480,403,540])
(.done [11,205,802,311]))
(.done [620])))
(.fork (.fork (.done [666,326,436,829,311])
(.done [666,326,436,311]))
(.done [270,950,540,829,311])))
private theorem test13d5 : verify pool buyer (upper buyer) 13 5 path13d5=true := by decide +kernel
theorem proof13d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 13 (2^5) :=
  NativeUpperPathAPI.sound inv fund test13d5
private def path29d5 : Tree := (.fork (.fork (.done [874,714,284,722,853,829,311])
(.fork (.fork (.done [874,714,284,656,425,228,834,305])
(.fork (.fork (.done [549,421,205,479,311])
(.done [620]))
(.done [666,326,408,670,173,800,311])))
(.fork (.done [666,326,757,799,311])
(.fork (.done [874,714,284,436,988,319,615,311])
(.done [620,764,520,760,45,94,199])))))
(.fork (.fork (.fork (.done [385,797,445,311])
(.done [385,650,209,687,797,445,311]))
(.done [222,756,311]))
(.fork (.done [385,797,25,878,877,311])
(.done [666,326,541,402,953,589,543,797,25,878,877,311]))))
private theorem test29d5 : verify pool buyer (upper buyer) 29 5 path29d5=true := by decide +kernel
theorem proof29d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 29 (2^5) :=
  NativeUpperPathAPI.sound inv fund test29d5
end CollatzConjecture.Profile112FirstForest

namespace CollatzConjecture.Profile112FirstForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile112FirstForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path3d3 : Tree := (.fork (.fork (.fork (.done [620])
(.done [874,714,284]))
(.fork (.done [874,714,284,682,65,263,42,819,753,23,620,29,436,311])
(.fork (.fork (.fork (.done [205,272,133,255,829,311])
(.done [222,479,311]))
(.fork (.done [874,714,284])
(.done [874,714,284,255,829,311])))
(.done [620,29,436,311]))))
(.done [451,743,1011,1009,620,29,436,311]))
private theorem test3d3 : verify pool buyer (upper buyer) 3 3 path3d3=true := by decide +kernel
theorem proof3d3 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3 (2^3) :=
  NativeUpperPathAPI.sound inv fund test3d3
private def path7d6 : Tree := (.done [874,714,284,436,311])
private theorem test7d6 : verify pool buyer (upper buyer) 7 6 path7d6=true := by decide +kernel
theorem proof7d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7 (2^6) :=
  NativeUpperPathAPI.sound inv fund test7d6
private def path39d7 : Tree := (.fork (.fork (.done [385,877,214,992,355])
(.fork (.done [222,799,214,992,355])
(.done [385,445,214,992,355])))
(.fork (.done [666,326,1027,445,214,992,355])
(.done [222,799,214,992,311])))
private theorem test39d7 : verify pool buyer (upper buyer) 39 7 path39d7=true := by decide +kernel
theorem proof39d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 39 (2^7) :=
  NativeUpperPathAPI.sound inv fund test39d7
private def path103d7 : Tree := (.fork (.fork (.fork (.fork (.done [385,980,481,396,470,464])
(.fork (.done [1024,324,468,231])
(.done [385,980,481,779,890,224,227,216])))
(.fork (.done [779,578,498])
(.done [396,266])))
(.fork (.done [698,27,10,664,782,711,931,901,231])
(.done [874,714,284,619,33,129,992,355])))
(.fork (.fork (.done [205,248,352,990,562,438,311])
(.done [205,406,592]))
(.fork (.done [874,714,284,29,724,617,992,355])
(.fork (.done [270,718,592])
(.done [391,619,438,311])))))
private theorem test103d7 : verify pool buyer (upper buyer) 103 7 path103d7=true := by decide +kernel
theorem proof103d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 103 (2^7) :=
  NativeUpperPathAPI.sound inv fund test103d7
private def path23d5 : Tree := (.fork (.fork (.fork (.fork (.done [222,479,311])
(.fork (.done [424,657,436,311])
(.done [598,873,195,572,347,871,161,799,311])))
(.fork (.fork (.done [385,851,592,406,255,829,311])
(.done [238,234,29,593,850,255,829,311]))
(.done [424,657,436,311])))
(.done [385,877,311]))
(.fork (.done [874,714,284,436,311])
(.fork (.done [874,714,284,682,65,313,679,122,749,23,620,29,992,355])
(.fork (.done [238,234,620,29,925])
(.fork (.done [152,574,311])
(.done [385,992,355]))))))
private theorem test23d5 : verify pool buyer (upper buyer) 23 5 path23d5=true := by decide +kernel
theorem proof23d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 23 (2^5) :=
  NativeUpperPathAPI.sound inv fund test23d5
private def path15d4 : Tree := (.fork (.fork (.fork (.fork (.done [620])
(.done [385,797]))
(.done [238,234,836,458,833,436,311]))
(.fork (.done [22])
(.done [620])))
(.fork (.fork (.fork (.done [1008,1010,521])
(.fork (.done [22])
(.done [620])))
(.fork (.fork (.done [22,799,311])
(.fork (.fork (.done [936,735,583,503,901])
(.done [874,714,284,214,992,355]))
(.done [22,436,311])))
(.done [451,810,436,311])))
(.fork (.done [620,397,779,892])
(.done [451,810,436,311]))))
private theorem test15d4 : verify pool buyer (upper buyer) 15 4 path15d4=true := by decide +kernel
theorem proof15d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 15 (2^4) :=
  NativeUpperPathAPI.sound inv fund test15d4
end CollatzConjecture.Profile112FirstForest
