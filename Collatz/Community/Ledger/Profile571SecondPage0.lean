import Collatz.Community.Ledger.Profile571SecondForms
namespace CollatzConjecture.Profile571SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile571SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d8 : Tree := (.fork (.fork (.fork (.fork (.done [890,1084,1057,571,696,1083,101])
(.fork (.done [975,805,1262,575,754])
(.done [890,1084,954,269,593,160])))
(.done [1384,39,1057,571,696,942]))
(.done [975,303,305,490,457]))
(.fork (.done [890,1172,898,97,303,305,490,268,758])
(.fork (.fork (.done [914,416,101])
(.fork (.done [97,1137,83,467,848,581,101])
(.fork (.fork (.done [890,1084,1370])
(.fork (.done [1138,952])
(.done [914,1061,95])))
(.done [890,1084,1370,1236,775]))))
(.done [890,1084,754,457]))))
private theorem test0d8 : verify pool buyer (upper buyer) 0 8 path0d8=true := by decide +kernel
theorem proof0d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^8) :=
  NativeUpperPathAPI.sound inv fund test0d8
private def path128d9 : Tree := (.fork (.fork (.done [890,1084,1141,472,727,239,123,457])
(.fork (.done [890,338,230,268,758,581,101])
(.done [890,420,1381,1194,457])))
(.fork (.fork (.fork (.done [890,420,1381,727,1083,101])
(.fork (.fork (.done [890,1084,542,952,1373])
(.done [1384,574,727,848,457]))
(.done [914,278,254])))
(.fork (.fork (.done [97,1334,9,457])
(.fork (.done [914,712,727,1083,101])
(.done [890,739,297,95])))
(.fork (.done [831,879,727,1083,101])
(.done [890,739,297,942,457]))))
(.fork (.fork (.done [890,338,1194])
(.done [621,268,952]))
(.done [1384,39,727,1083,101]))))
private theorem test128d9 : verify pool buyer (upper buyer) 128 9 path128d9=true := by decide +kernel
theorem proof128d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 128 (2^9) :=
  NativeUpperPathAPI.sound inv fund test128d9
private def path384d9 : Tree := (.fork (.fork (.done [1384,39,230,297])
(.fork (.fork (.done [914,712,754,581,101])
(.done [303,888,575,713,592]))
(.fork (.done [1384,566,575,606,552,1063,1043,592])
(.fork (.done [890,1084,245,373,592])
(.done [914,712,754])))))
(.fork (.fork (.done [890,1084,954,2,16,309,331,1043,592])
(.done [1384,566,600,1002]))
(.fork (.fork (.done [890,1084,1370,663,592])
(.done [1093,1094,406,1002]))
(.done [975,346,1230,457]))))
private theorem test384d9 : verify pool buyer (upper buyer) 384 9 path384d9=true := by decide +kernel
theorem proof384d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 384 (2^9) :=
  NativeUpperPathAPI.sound inv fund test384d9
private def path64d7 : Tree := (.fork (.fork (.fork (.done [975,484,505,316,269,23,460,95])
(.done [890,1084,954,809,269,100]))
(.done [890,1084,954,809,754,1061,1219,1222,384,307]))
(.fork (.fork (.fork (.done [890,1084,1370,677,592,23,460,95])
(.done [1384,39,230,754,1061,1219,789,23,460,95]))
(.fork (.done [890,1084,590,269,23,460,95])
(.done [1384,39,230,754])))
(.done [914,269,23,460,95])))
private theorem test64d7 : verify pool buyer (upper buyer) 64 7 path64d7=true := by decide +kernel
theorem proof64d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 64 (2^7) :=
  NativeUpperPathAPI.sound inv fund test64d7
private def path32d6 : Tree := (.fork (.fork (.done [975,977,138,59,303,305,319,824,1001,1283,269,457])
(.done [1384,46,303,305,490,296,174,438,1001,1283,269,457]))
(.done [1384,46,338,1057,940,269,457]))
private theorem test32d6 : verify pool buyer (upper buyer) 32 6 path32d6=true := by decide +kernel
theorem proof32d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 32 (2^6) :=
  NativeUpperPathAPI.sound inv fund test32d6
private def path16d5 : Tree := (.fork (.fork (.done [890,1260,781,990,1267,1174,1324,646,1216,769,941,507,570,166,1061,1163,269,457])
(.fork (.fork (.fork (.done [914,592,416,1083,101])
(.done [914,592,416,581,101]))
(.done [914,311,953,1042,269]))
(.done [338,1170,883,1089,1001,1283,269,1083,101])))
(.fork (.fork (.done [1057,940,23,460,457])
(.done [914,676,206,907,1235,1367,1369,269,457]))
(.fork (.done [890,1084,1141,362,954,1299,869,754,1061,1163,23,460,457])
(.done [1247,1170,883,1089,722,854,53,398,42,1057,940,23,460,457]))))
private theorem test16d5 : verify pool buyer (upper buyer) 16 5 path16d5=true := by decide +kernel
theorem proof16d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 16 (2^5) :=
  NativeUpperPathAPI.sound inv fund test16d5
private def path8d5 : Tree := (.fork (.fork (.fork (.done [338,799,547,363,230,754,788,1061,1163,574,548,1365])
(.done [801,1248,961,277,921,1140,590,574,548,1365]))
(.fork (.done [338,363,230,754])
(.fork (.done [338,136,1086,230,754,1235,1367,1369,677,269,460,457])
(.fork (.done [1384,1170,727,467,848,581,101,23,460,457])
(.fork (.done [1384,1170,727,101,23,460,457])
(.fork (.done [356,157,569,503])
(.done [974,754,311,953])))))))
(.fork (.done [975,991,1194,628,1131,753,936])
(.fork (.fork (.done [975,1194,483,269,581,101,23,460,95])
(.done [975,1194,825,318,754,1043,952,310,548,581,101,23,460,95]))
(.done [1384,397,394,727,23,460,95]))))
private theorem test8d5 : verify pool buyer (upper buyer) 8 5 path8d5=true := by decide +kernel
theorem proof8d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 8 (2^5) :=
  NativeUpperPathAPI.sound inv fund test8d5
private def path24d5 : Tree := (.fork (.fork (.fork (.done [914,712,754,457])
(.done [914,712,550,859,203,166,1061,1163,676,1368,1366,1234,416,581,23,460,95]))
(.fork (.fork (.done [1384,46,1194,483,1056,269,22])
(.fork (.done [975,517,1194,1342,1057,416,101])
(.done [890,253,402,406,840,483,1056,727,101])))
(.done [1384,46,230,1057,23,457])))
(.fork (.done [890,1260,781,909,644,990,484,921,621,230,727,23,460,457])
(.fork (.done [1384,46,1194,1056,727,23,460,457])
(.done [914,712,727,23,460,457]))))
private theorem test24d5 : verify pool buyer (upper buyer) 24 5 path24d5=true := by decide +kernel
theorem proof24d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 24 (2^5) :=
  NativeUpperPathAPI.sound inv fund test24d5
private def path4d5 : Tree := (.fork (.fork (.fork (.done [914,1139,754,482,1056,727,770,18,22,134,457])
(.done [890,253,402,1186,301,901,952,906,1040]))
(.fork (.done [890,253,402,1140,590,1162,1060,1351,727,770,22,134,457])
(.fork (.fork (.done [890,348,406,601,727,460,457])
(.done [1186,159,579,952,310,676,430]))
(.fork (.done [766,885,1140,952,310,278])
(.done [914,1139,754])))))
(.fork (.fork (.done [890,253,402,268])
(.done [890,253,402,1186,159,579,268]))
(.done [914,1139,754,937,1214,383,450,913,268])))
private theorem test4d5 : verify pool buyer (upper buyer) 4 5 path4d5=true := by decide +kernel
theorem proof4d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4 (2^5) :=
  NativeUpperPathAPI.sound inv fund test4d5
private def path20d7 : Tree := (.fork (.fork (.done [890,916,1245,78,1057,483,268])
(.done [975,1275,1333,1057,483,268]))
(.done [890,253,402,489,56,504,1057,483,268]))
private theorem test20d7 : verify pool buyer (upper buyer) 20 7 path20d7=true := by decide +kernel
theorem proof20d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 20 (2^7) :=
  NativeUpperPathAPI.sound inv fund test20d7
private def path84d8 : Tree := (.fork (.fork (.done [1310,611,1089,1140,1378,1138,676])
(.fork (.done [890,138,59,480,376,1112,309,617])
(.fork (.fork (.done [890,1252,1140,1378])
(.done [354,972,1195,1057,847,135]))
(.done [890,138,59,480,376,1112]))))
(.fork (.done [975,1095,494,1057,483,906,208,45])
(.fork (.fork (.fork (.done [1304,1116,592,1198,101])
(.done [1304,1116,1300,754,101]))
(.done [975,1032,733,1295,22]))
(.done [975,1095,932,680,906,537,431,189]))))
private theorem test84d8 : verify pool buyer (upper buyer) 84 8 path84d8=true := by decide +kernel
theorem proof84d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 84 (2^8) :=
  NativeUpperPathAPI.sound inv fund test84d8
end CollatzConjecture.Profile571SecondForest

namespace CollatzConjecture.Profile571SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile571SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path212d8 : Tree := (.fork (.fork (.fork (.done [975,303,305,755,574,229,952])
(.done [975,303,305,1195,169,851,229,952]))
(.fork (.done [890,154,1269,1230,23,460,847,942])
(.done [975,303,305])))
(.fork (.fork (.fork (.done [975,1152,376,1112])
(.done [890,1308,1019,1140,590,676]))
(.fork (.done [164,1316,1140,1370,44,209,907,676])
(.done [164,1316,1140,968,676])))
(.fork (.done [914,553,607,1167,953,676])
(.done [890,1308,1019,1140,590,676]))))
private theorem test212d8 : verify pool buyer (upper buyer) 212 8 path212d8=true := by decide +kernel
theorem proof212d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 212 (2^8) :=
  NativeUpperPathAPI.sound inv fund test212d8
private def path52d7 : Tree := (.fork (.done [914,1139,459,457])
(.fork (.fork (.done [914,1139,676,904,1111])
(.fork (.done [914,1139,1057,483,789,135])
(.done [914,1139,459,846,85,135])))
(.done [914,1139,459,846,461,84,135])))
private theorem test52d7 : verify pool buyer (upper buyer) 52 7 path52d7=true := by decide +kernel
theorem proof52d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 52 (2^7) :=
  NativeUpperPathAPI.sound inv fund test52d7
private def path116d10 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1140,1057,789,1135,942])
(.fork (.done [489,1057,789,756,287,146,1035])
(.fork (.done [489,1350,210,109,1222])
(.done [489,1350,109,1222]))))
(.done [890,814,498,789,85,92,942]))
(.done [1162,1060,147,1079]))
(.done [914,1139,459,135]))
(.done [130,1187,483,268]))
private theorem test116d10 : verify pool buyer (upper buyer) 116 10 path116d10=true := by decide +kernel
theorem proof116d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 116 (2^10) :=
  NativeUpperPathAPI.sound inv fund test116d10
private def path628d12 : Tree := (.fork (.fork (.fork (.fork (.done [914,1139,459,846,135])
(.done [914,1139,1057,789,135]))
(.fork (.done [1310,1057,789,35,526,352])
(.done [1310,1057,789,67,1035])))
(.done [914,1139,1057,483,268]))
(.fork (.fork (.done [890,814,145,498,268])
(.done [914,1139,754,1035]))
(.fork (.done [914,1139,727,944,1083,94,290,637])
(.fork (.done [914,1139,530,637])
(.done [975,731,1071,461,637])))))
private theorem test628d12 : verify pool buyer (upper buyer) 628 12 path628d12=true := by decide +kernel
theorem proof628d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 628 (2^12) :=
  NativeUpperPathAPI.sound inv fund test628d12
private def path2676d12 : Tree := (.fork (.fork (.fork (.fork (.done [914,1139,1057,1135,942])
(.fork (.fork (.done [975,1194,603,147,1293,204,0,1079])
(.fork (.done [1148,1057,207])
(.done [729,1350,1035])))
(.fork (.done [975,1194,1035])
(.done [914,677,592,1198,295]))))
(.done [890,814,631,1135,307]))
(.done [890,138,459,846,85,221,637]))
(.done [975,1194,498,268]))
private theorem test2676d12 : verify pool buyer (upper buyer) 2676 12 path2676d12=true := by decide +kernel
theorem proof2676d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2676 (2^12) :=
  NativeUpperPathAPI.sound inv fund test2676d12
private def path1652d11 : Tree := (.done [914,1139,459,457])
private theorem test1652d11 : verify pool buyer (upper buyer) 1652 11 path1652d11=true := by decide +kernel
theorem proof1652d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1652 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1652d11
private def path372d9 : Tree := (.fork (.done [914,1139,1057,483,268])
(.done [914,1139,459,135]))
private theorem test372d9 : verify pool buyer (upper buyer) 372 9 path372d9=true := by decide +kernel
theorem proof372d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 372 (2^9) :=
  NativeUpperPathAPI.sound inv fund test372d9
private def path244d8 : Tree := (.fork (.done [914,1139,459,457])
(.fork (.fork (.done [914,1139,459,846,135])
(.fork (.done [914,1139,459,846,85,22])
(.fork (.done [991,1057,789,756,699,289])
(.fork (.done [914,906,100,94,135])
(.done [58,754,135])))))
(.fork (.fork (.fork (.done [914,1139,468])
(.fork (.done [914,1139,606,255])
(.done [914,1139,789,756,289])))
(.done [914,1139,459,846,135]))
(.fork (.fork (.done [914,575,953,676])
(.done [975,1093,1194]))
(.done [914,1139,468])))))
private theorem test244d8 : verify pool buyer (upper buyer) 244 8 path244d8=true := by decide +kernel
theorem proof244d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 244 (2^8) :=
  NativeUpperPathAPI.sound inv fund test244d8
private def path12d5 : Tree := (.fork (.fork (.fork (.fork (.done [1264,1212,406,1056,1350,1222])
(.done [1264,1212,406,843,1370,907]))
(.done [890,138,59,558,426,359,727,770,134,457]))
(.done [890,138,59,558,426,359]))
(.fork (.fork (.done [890,814,498])
(.fork (.fork (.fork (.done [890,138,59,1201,332,1241])
(.done [914,379]))
(.done [1140,1116,591,459,322,461,84,457]))
(.fork (.fork (.done [484,590,754,943,307])
(.done [890,1084,719,1350,1061,1222]))
(.done [914,379]))))
(.done [890,138,59,598,1101,1350,1222])))
private theorem test12d5 : verify pool buyer (upper buyer) 12 5 path12d5=true := by decide +kernel
theorem proof12d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12 (2^5) :=
  NativeUpperPathAPI.sound inv fund test12d5
private def path28d7 : Tree := (.fork (.fork (.done [336,691,596,359,268])
(.fork (.fork (.done [1304,30,906,207,605,278])
(.fork (.done [1394,165,1102,1222])
(.fork (.done [890,986,281,378,714])
(.done [1024,61,316]))))
(.fork (.done [1055,488,359,592,416,240,467,848,581,100])
(.fork (.fork (.fork (.fork (.done [380,1303,539])
(.done [1304,1116,727,360,637]))
(.done [1304,1116,1138,763]))
(.done [1304,219,754,89,709]))
(.done [1304,278])))))
(.fork (.done [890,1252,133,1088,1386,618,334,1016,1075,297,457])
(.fork (.done [914,676])
(.done [1394,165,423,1046,1075,297,789,942,100]))))
private theorem test28d7 : verify pool buyer (upper buyer) 28 7 path28d7=true := by decide +kernel
theorem proof28d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 28 (2^7) :=
  NativeUpperPathAPI.sound inv fund test28d7
private def path92d7 : Tree := (.fork (.fork (.fork (.fork (.done [1150,598,1098,1101,468,431,677,1042])
(.done [914,379,585,590,1057,483]))
(.done [558,488,590,1057,483,134,457]))
(.fork (.fork (.done [914,676,430,469,575,874,1376])
(.done [303,318,935,1101,328,94,457]))
(.done [890,1252,165,354,1194,753,936,482,1056,468,431,677,1042])))
(.fork (.done [890,138,59,1052,1154,1194,683,297,268])
(.done [1024,61,488,1075,194,979,1192,297,268])))
private theorem test92d7 : verify pool buyer (upper buyer) 92 7 path92d7=true := by decide +kernel
theorem proof92d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 92 (2^7) :=
  NativeUpperPathAPI.sound inv fund test92d7
private def path60d8 : Tree := (.fork (.fork (.done [890,138,59,303,305,1129,297])
(.fork (.fork (.fork (.fork (.done [484,338,754,65,789])
(.done [484,338,538]))
(.done [58,513]))
(.fork (.fork (.done [890,814,498,637])
(.done [914,1139,468,593,1043]))
(.done [58,268])))
(.fork (.fork (.done [890,1326,1140,1116])
(.done [484,338,727,457]))
(.fork (.done [914,1139,230])
(.done [890,814,498,1294,67,1105,789,268])))))
(.done [890,814,498,1288,1222]))
private theorem test60d8 : verify pool buyer (upper buyer) 60 8 path60d8=true := by decide +kernel
theorem proof60d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 60 (2^8) :=
  NativeUpperPathAPI.sound inv fund test60d8
end CollatzConjecture.Profile571SecondForest

namespace CollatzConjecture.Profile571SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile571SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path188d8 : Tree := (.fork (.fork (.fork (.done [890,814,498,677,278,953])
(.fork (.done [890,814,498])
(.done [890,1152,376,1112])))
(.done [974,1140,954,1043]))
(.done [890,814,498,358]))
private theorem test188d8 : verify pool buyer (upper buyer) 188 8 path188d8=true := by decide +kernel
theorem proof188d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 188 (2^8) :=
  NativeUpperPathAPI.sound inv fund test188d8
private def path124d7 : Tree := (.fork (.fork (.fork (.done [890,1084,727,360,637])
(.done [890,1084,1343,358,268]))
(.fork (.done [914,1139,952,310,676])
(.done [914,1139,591,1370,107,431,268])))
(.fork (.fork (.done [484,362,1138,676])
(.done [801,1313,230,513,574,952,310]))
(.done [484,1140,727,100,268])))
private theorem test124d7 : verify pool buyer (upper buyer) 124 7 path124d7=true := by decide +kernel
theorem proof124d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 124 (2^7) :=
  NativeUpperPathAPI.sound inv fund test124d7
private def path2d7 : Tree := (.fork (.fork (.done [303,305,941,1283,727,944,100,580,416])
(.fork (.fork (.done [727,1061,1163,906,416])
(.done [727,360,637]))
(.fork (.fork (.done [914,712,1282,1220,23,84,236,637])
(.done [914,712,727,360,637]))
(.done [303,305,581]))))
(.fork (.done [303,305,1072,857,998,561,1074,727,360,637])
(.done [303,305,23,84,134,457])))
private theorem test2d7 : verify pool buyer (upper buyer) 2 7 path2d7=true := by decide +kernel
theorem proof2d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2 (2^7) :=
  NativeUpperPathAPI.sound inv fund test2d7
private def path66d7 : Tree := (.fork (.done [303,305,743,827,813,997,1215,936,727,360,637])
(.fork (.fork (.done [303,305,23,84,134,457])
(.fork (.fork (.done [890,739,297,581,1082])
(.fork (.done [831,879,906,581,1082])
(.done [1209,374,248,759,581,1082])))
(.done [914,712,754,236,637])))
(.fork (.fork (.fork (.fork (.done [890,832,223,676])
(.fork (.done [1095,414])
(.done [1095,966,1369])))
(.done [890,227,931,1140,592]))
(.fork (.done [890,138,23,84,134,457])
(.done [831,879,565,1116,1235])))
(.fork (.done [914,712,23,84,134,457])
(.done [890,253,402,1140,592])))))
private theorem test66d7 : verify pool buyer (upper buyer) 66 7 path66d7=true := by decide +kernel
theorem proof66d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 66 (2^7) :=
  NativeUpperPathAPI.sound inv fund test66d7
private def path34d6 : Tree := (.fork (.fork (.fork (.done [1169,543,727,100,580])
(.done [1169,543,754]))
(.fork (.fork (.done [303,305,489,23,84,637])
(.done [1320,1169,543,590,23,84,942,134,457]))
(.fork (.done [1320,1169,543,727,1083,580])
(.done [303,305,1288]))))
(.done [890,253,402,937,1214,1000,754,1061,1163,23,84,134,457]))
private theorem test34d6 : verify pool buyer (upper buyer) 34 6 path34d6=true := by decide +kernel
theorem proof34d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 34 (2^6) :=
  NativeUpperPathAPI.sound inv fund test34d6
private def path18d5 : Tree := (.fork (.fork (.done [890,814,631,632,1287,1056,754,1061,1163,23,84,635,656])
(.fork (.done [406,841,939,1342,754,1061,1163,581,1082])
(.done [406,841,939,1283,754,581,1082])))
(.fork (.fork (.done [890,253,402,1140,754,23,460,95])
(.done [406,601,754,23,460,457]))
(.fork (.fork (.fork (.fork (.done [801,1089,755,459,322,95])
(.done [890,814,383,201,754,1061,1163,23,460,457]))
(.fork (.done [303,305,416])
(.done [406,601,754,1061,1163,581])))
(.fork (.done [890,814,631,1056,754,1061,1163,23,460,95])
(.done [890,814,631,1056,754,1061,1163,416])))
(.done [890,253,402,1140,754,1061,1163,581,1082]))))
private theorem test18d5 : verify pool buyer (upper buyer) 18 5 path18d5=true := by decide +kernel
theorem proof18d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 18 (2^5) :=
  NativeUpperPathAPI.sound inv fund test18d5
private def path10d5 : Tree := (.fork (.fork (.done [890,253,402,754,1061,1163,268])
(.done [925,1267,484,276,103,173,754,1061,1163,268]))
(.fork (.done [890,253,402,1215,936,268])
(.fork (.done [890,253,402,754,1061,1163,268])
(.done [303,305,297,268]))))
private theorem test10d5 : verify pool buyer (upper buyer) 10 5 path10d5=true := by decide +kernel
theorem proof10d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 10 (2^5) :=
  NativeUpperPathAPI.sound inv fund test10d5
private def path26d5 : Tree := (.fork (.fork (.fork (.fork (.done [1202,246,540,126,268])
(.done [1095,1069,1140,513,217,268]))
(.done [890,253,402,268]))
(.fork (.done [1304,608,268])
(.fork (.done [890,253,402,268])
(.done [1320,975,444,178,446,374,232,33,413,297,1283,268]))))
(.fork (.fork (.fork (.done [376,1112,77,957,592])
(.done [831,609,1141,47,39,363,1001,1339,268]))
(.done [890,1260,143,781,734,923,514,1250,960,1067,610,1065,590,268]))
(.fork (.fork (.done [1012,776,609,1141,1374,1042,268])
(.done [890,253,402,297]))
(.done [890,814,936,268]))))
private theorem test26d5 : verify pool buyer (upper buyer) 26 5 path26d5=true := by decide +kernel
theorem proof26d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 26 (2^5) :=
  NativeUpperPathAPI.sound inv fund test26d5
private def path6d5 : Tree := (.fork (.fork (.fork (.fork (.done [890,814,498,297,1235,1367,1369,23,84,95])
(.fork (.done [890,1326,62,1269,1230])
(.done [1384,46,919,754,1235,1367,1369,677,592,23,84,95])))
(.fork (.done [1304,1141,727,944,100,580,23,84,457])
(.done [303,305,727,944,1083,101,134,457])))
(.fork (.fork (.fork (.done [303,305,459,846,461,84,95])
(.done [406,283,1056,459,846,461,84,457]))
(.fork (.done [890,814,498,134,457])
(.fork (.done [406,415,727,360,637])
(.done [303,305,368,87,1061,1220,134,457]))))
(.done [375,727,944,1083,101,134,457])))
(.done [303,305,296,1195,268]))
private theorem test6d5 : verify pool buyer (upper buyer) 6 5 path6d5=true := by decide +kernel
theorem proof6d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6 (2^5) :=
  NativeUpperPathAPI.sound inv fund test6d5
private def path22d7 : Tree := (.fork (.done [1057,1283,268])
(.fork (.fork (.fork (.done [1350,982,707,285,134,457])
(.done [1057,134,457]))
(.done [1057,1283,581,1082,134,457]))
(.fork (.fork (.fork (.fork (.done [459,457])
(.done [459,846,95]))
(.done [1057,23,84,95]))
(.done [727,360,637]))
(.fork (.fork (.fork (.fork (.done [1057])
(.done [406,1164]))
(.done [270,1109]))
(.fork (.done [1057,211,1061,1220,134,457])
(.done [1057,134,457])))
(.done [459,457])))))
private theorem test22d7 : verify pool buyer (upper buyer) 22 7 path22d7=true := by decide +kernel
theorem proof22d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 22 (2^7) :=
  NativeUpperPathAPI.sound inv fund test22d7
private def path86d8 : Tree := (.fork (.done [303,305,1283,268])
(.fork (.done [406,1056,414,1077,210,573,1005,1220,23,93,635,656])
(.done [406,1056,414,1077,210,573,1005,1220,23,93,95])))
private theorem test86d8 : verify pool buyer (upper buyer) 86 8 path86d8=true := by decide +kernel
theorem proof86d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 86 (2^8) :=
  NativeUpperPathAPI.sound inv fund test86d8
private def path214d10 : Tree := (.fork (.fork (.fork (.done [406,940,861,51,211,1061,1220,23,1196,637])
(.done [406,940,1219,1290,1220,23,1196,637]))
(.fork (.done [303,305,297,1352,320,267,942,95])
(.fork (.fork (.fork (.done [929,248,581,1082,710,1079,942,95])
(.fork (.fork (.fork (.fork (.fork (.done [554,297,945,942,637])
(.fork (.done [248,581])
(.done [1315,1232,239,637])))
(.done [248,84,323,457]))
(.fork (.done [248,581])
(.done [117,1232,239,637])))
(.done [303,680,530,1196,637]))
(.done [406,524,211,637])))
(.done [1315,1392,754,1352,320,267,84,323,942,95]))
(.done [406,940,453,525,1220,23,95]))))
(.done [1384,754,268]))
private theorem test214d10 : verify pool buyer (upper buyer) 214 10 path214d10=true := by decide +kernel
theorem proof214d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 214 (2^10) :=
  NativeUpperPathAPI.sound inv fund test214d10
end CollatzConjecture.Profile571SecondForest

namespace CollatzConjecture.Profile571SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile571SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path726d10 : Tree := (.fork (.fork (.done [303,305,297,95])
(.done [303,305,1283,268]))
(.fork (.fork (.done [303,305,297,95,657,634,637])
(.fork (.fork (.fork (.fork (.done [303,305,1283,268])
(.done [303,305,297,95]))
(.done [406,685,80,1220,268,23,84,847,457]))
(.fork (.done [303,305,297,95])
(.done [303,305,92,22])))
(.fork (.done [303,305,297,95])
(.done [303,305,1283,268]))))
(.fork (.done [303,305,1283,268])
(.done [303,305,297,95]))))
private theorem test726d10 : verify pool buyer (upper buyer) 726 10 path726d10=true := by decide +kernel
theorem proof726d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 726 (2^10) :=
  NativeUpperPathAPI.sound inv fund test726d10
private def path470d9 : Tree := (.done [406,1056,727,360,637])
private theorem test470d9 : verify pool buyer (upper buyer) 470 9 path470d9=true := by decide +kernel
theorem proof470d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 470 (2^9) :=
  NativeUpperPathAPI.sound inv fund test470d9
private def path54d7 : Tree := (.done [303,305,507,1288,268])
private theorem test54d7 : verify pool buyer (upper buyer) 54 7 path54d7=true := by decide +kernel
theorem proof54d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 54 (2^7) :=
  NativeUpperPathAPI.sound inv fund test54d7
private def path118d11 : Tree := (.fork (.fork (.done [1032,733,507,100,580,849,27])
(.done [303,305,592,416]))
(.fork (.fork (.fork (.fork (.done [193,1057,23,637])
(.fork (.done [914,1043,23,95])
(.fork (.fork (.done [914,1358,656])
(.done [914,1358,93,656]))
(.fork (.done [914,416])
(.done [914,100,1082])))))
(.fork (.done [914,416])
(.done [914,1043,100,1082])))
(.fork (.done [193,248,1199,416])
(.done [914,100,1082])))
(.fork (.done [1032,733,507,1358,656])
(.done [303,305,592,416]))))
private theorem test118d11 : verify pool buyer (upper buyer) 118 11 path118d11=true := by decide +kernel
theorem proof118d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 118 (2^11) :=
  NativeUpperPathAPI.sound inv fund test118d11
private def path1142d12 : Tree := (.fork (.fork (.done [1238,331,1235,1367,100,1082])
(.done [406,838,1222,100,1082,457]))
(.fork (.done [890,739,1350,573,1005,1220,239,457])
(.fork (.done [303,305,160,100,1082,457])
(.done [303,305,160,100,1082]))))
private theorem test1142d12 : verify pool buyer (upper buyer) 1142 12 path1142d12=true := by decide +kernel
theorem proof1142d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1142 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1142d12
private def path3190d12 : Tree := (.fork (.fork (.fork (.fork (.done [486,248,100,844,942,95])
(.fork (.done [1095,297,442,13])
(.done [486,1350,982,429,789,942,95])))
(.fork (.done [521,248,23,84,635,656])
(.done [521,248,239,95])))
(.fork (.fork (.done [521,248,23,95])
(.fork (.fork (.done [486,248,100,848])
(.done [486,248,23]))
(.fork (.fork (.done [486,1350,1197,637])
(.done [486,248,239,37]))
(.done [486,248,100,844,942,95]))))
(.fork (.done [521,1057,1083,848,114])
(.fork (.fork (.done [1180,248,773,641,464,95])
(.done [486,248,23,95]))
(.done [521,248,23,84,656])))))
(.done [890,739,248,100,1082]))
private theorem test3190d12 : verify pool buyer (upper buyer) 3190 12 path3190d12=true := by decide +kernel
theorem proof3190d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3190 (2^12) :=
  NativeUpperPathAPI.sound inv fund test3190d12
private def path630d11 : Tree := (.done [890,739,1057,1060,457])
private theorem test630d11 : verify pool buyer (upper buyer) 630 11 path630d11=true := by decide +kernel
theorem proof630d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 630 (2^11) :=
  NativeUpperPathAPI.sound inv fund test630d11
private def path1654d12 : Tree := (.fork (.fork (.done [406,695,571,67,1079,124,637])
(.fork (.done [890,739,727,944,95])
(.done [187,1029,67,1079,95])))
(.fork (.done [303,305,548,67,1079,95])
(.done [890,739,727,944,95])))
private theorem test1654d12 : verify pool buyer (upper buyer) 1654 12 path1654d12=true := by decide +kernel
theorem proof1654d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1654 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1654d12
private def path3702d12 : Tree := (.fork (.done [890,739,727,944,95])
(.fork (.fork (.done [406,500,95])
(.done [1323,278,210,1164,95]))
(.fork (.fork (.fork (.done [406,571,210,1164])
(.done [406,500]))
(.fork (.fork (.done [187,51,1164])
(.done [406,500]))
(.fork (.fork (.done [406,500,19,1354,10,942])
(.fork (.done [343,981,1081,111,942])
(.done [343,282,19,847,637])))
(.done [1383,1142,67,1079,847,656]))))
(.fork (.done [1057,210,1164])
(.done [414])))))
private theorem test3702d12 : verify pool buyer (upper buyer) 3702 12 path3702d12=true := by decide +kernel
theorem proof3702d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3702 (2^12) :=
  NativeUpperPathAPI.sound inv fund test3702d12
private def path374d11 : Tree := (.fork (.fork (.done [303,305,592,416,95])
(.fork (.done [1320,297,1194,95])
(.done [890,739,1350,982,90,1031,789,266,1353,95])))
(.fork (.fork (.fork (.fork (.fork (.fork (.done [1320,592,416,95])
(.done [672,578,592,416,849]))
(.done [672,130,239,15,95]))
(.fork (.done [672,1057,1197,236,637])
(.done [1320,592,416,849])))
(.done [890,739,1057,1060,1352,267,1079,1197,236,637]))
(.done [890,739,727,944,1197,236,637]))
(.fork (.done [303,305,592,416,95])
(.done [1320,592,416,849]))))
private theorem test374d11 : verify pool buyer (upper buyer) 374 11 path374d11=true := by decide +kernel
theorem proof374d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 374 (2^11) :=
  NativeUpperPathAPI.sound inv fund test374d11
private def path1398d12 : Tree := (.fork (.done [890,739,414,1059,95])
(.fork (.done [890,739,414,1059,849])
(.fork (.fork (.done [974,297,431,849])
(.done [1179,1230,583,95]))
(.fork (.done [1179,248,95])
(.fork (.fork (.done [890,739,727,944,457])
(.done [974,956,23,457]))
(.done [974,297,431,849]))))))
private theorem test1398d12 : verify pool buyer (upper buyer) 1398 12 path1398d12=true := by decide +kernel
theorem proof1398d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1398 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1398d12
private def path3446d12 : Tree := (.fork (.fork (.fork (.done [890,739,727,360,637])
(.done [489,1219,696,95]))
(.fork (.fork (.done [890,739,548,849])
(.done [1032,733,522,1059,95]))
(.fork (.done [890,739,727,360,637])
(.fork (.done [890,739,548,581,212,95])
(.done [890,190,548,849])))))
(.fork (.fork (.done [974,69,592,416,849])
(.done [303,305,548,849]))
(.done [890,739,1057,696,95])))
private theorem test3446d12 : verify pool buyer (upper buyer) 3446 12 path3446d12=true := by decide +kernel
theorem proof3446d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3446 (2^12) :=
  NativeUpperPathAPI.sound inv fund test3446d12
private def path886d11 : Tree := (.fork (.done [1320,489,570,1077,1352,267,788,573,1005,1220,239,325])
(.fork (.fork (.fork (.done [890,739,1057,23,84,457])
(.fork (.fork (.fork (.done [1320,592,95])
(.done [303,95]))
(.fork (.fork (.done [555,486,248,849,101,95])
(.done [1320,592,23,457]))
(.done [914,575,660,849])))
(.done [749,486,248,95])))
(.done [890,739,1057,95]))
(.fork (.fork (.fork (.done [974,592,508,292,95])
(.fork (.done [974,592,239,457])
(.done [974,592,239,37,95])))
(.done [914,570,1077,95]))
(.fork (.done [914,1282,23,1359,100,95])
(.done [914,1282,23,84,1359,100,95])))))
private theorem test886d11 : verify pool buyer (upper buyer) 886 11 path886d11=true := by decide +kernel
theorem proof886d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 886 (2^11) :=
  NativeUpperPathAPI.sound inv fund test886d11
end CollatzConjecture.Profile571SecondForest
