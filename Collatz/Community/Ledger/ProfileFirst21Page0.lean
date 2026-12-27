import Collatz.Community.Ledger.ProfileFirst21Forms
namespace CollatzConjecture.ProfileFirst21Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open ProfileFirst21Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d9 : Tree := (.fork (.fork (.fork (.done [916,1045,488,1284,448])
(.fork (.done [1299,488,432,975])
(.done [1130,1018,732])))
(.done [326,1481,335,1504,975,999,1196,235,1482]))
(.fork (.done [326,1050,578,258,939])
(.done [1485])))
private theorem test0d9 : verify pool buyer (upper buyer) 0 9 path0d9=true := by decide +kernel
theorem proof0d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^9) :=
  NativeUpperPathAPI.sound inv fund test0d9
private def path256d10 : Tree := (.done [326,1050,1118,1454,737,1284,448])
private theorem test256d10 : verify pool buyer (upper buyer) 256 10 path256d10=true := by decide +kernel
theorem proof256d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 256 (2^10) :=
  NativeUpperPathAPI.sound inv fund test256d10
private def path768d11 : Tree := (.fork (.done [326,1378,914,1059,432,975,999,939])
(.fork (.fork (.fork (.fork (.fork (.fork (.done [1299,61])
(.done [1299,1154]))
(.done [1299,489,1243]))
(.done [1212,1243,999,259]))
(.fork (.done [766,578])
(.fork (.done [1485,938,259])
(.done [766,1118,1376]))))
(.fork (.done [700,1523,1243,999,259])
(.fork (.done [326,1218,1396])
(.done [700,1118]))))
(.done [1485])))
private theorem test768d11 : verify pool buyer (upper buyer) 768 11 path768d11=true := by decide +kernel
theorem proof768d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 768 (2^11) :=
  NativeUpperPathAPI.sound inv fund test768d11
private def path1792d12 : Tree := (.fork (.fork (.fork (.fork (.done [1126,1525,999,939])
(.done [956,552,500,448]))
(.fork (.done [700,434,1032,1316,1161])
(.fork (.done [1485,1165,999,516,1236,22])
(.done [1485,1165,999,939]))))
(.fork (.done [1050,226,1327,1316,1161])
(.done [1212,1118,999,939])))
(.fork (.fork (.fork (.done [1212,1118,999,1196,1086,633])
(.fork (.done [1299,489,578,1413])
(.done [1485])))
(.fork (.done [730,773,1096,1136,448])
(.done [1485])))
(.done [1050,1118,999,939])))
private theorem test1792d12 : verify pool buyer (upper buyer) 1792 12 path1792d12=true := by decide +kernel
theorem proof1792d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1792 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1792d12
private def path3840d13 : Tree := (.done [410,1243,999,939])
private theorem test3840d13 : verify pool buyer (upper buyer) 3840 13 path3840d13=true := by decide +kernel
theorem proof3840d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3840 (2^13) :=
  NativeUpperPathAPI.sound inv fund test3840d13
private def path7936d13 : Tree := (.fork (.done [956,1420,1032,995,448])
(.fork (.done [1485,1165,630,1161])
(.fork (.fork (.fork (.fork (.fork (.done [1126,1118,274])
(.done [1121,1516,448]))
(.done [1126,1334,942,347]))
(.fork (.done [1126,1118,1516,448])
(.fork (.fork (.fork (.fork (.done [1299,737,1316,448])
(.done [1212,177]))
(.done [834,1468]))
(.fork (.fork (.done [326,605])
(.done [1121,220]))
(.done [1299,737,1196,634])))
(.done [326,1416]))))
(.done [1485,1165,1548]))
(.fork (.done [1212,1118,997,1084,448])
(.done [326,1050,1032,220,448])))))
private theorem test7936d13 : verify pool buyer (upper buyer) 7936 13 path7936d13=true := by decide +kernel
theorem proof7936d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7936 (2^13) :=
  NativeUpperPathAPI.sound inv fund test7936d13
private def path128d10 : Tree := (.fork (.fork (.fork (.done [1126,560,737,1284,1033,448])
(.done [1126,560,737,1136,448]))
(.fork (.done [654,1416,1544,1197,70,978])
(.fork (.done [1271,1118,258,1284])
(.done [1485,979]))))
(.fork (.fork (.done [326,1050,1118,258,1196,1516,448])
(.fork (.done [326,1050,1406,1227,602,1161])
(.fork (.done [1126,1154,1536,448])
(.done [326,61,1136,448]))))
(.done [326,1050,1406,1227,1483,512,1516,448])))
private theorem test128d10 : verify pool buyer (upper buyer) 128 10 path128d10=true := by decide +kernel
theorem proof128d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 128 (2^10) :=
  NativeUpperPathAPI.sound inv fund test128d10
private def path640d12 : Tree := (.fork (.fork (.done [700,488,999])
(.fork (.done [1126,1284,1327,1482])
(.done [1212,1118])))
(.fork (.done [326,1481,1261,1284,1327,1482])
(.fork (.done [1130,322,1189,999])
(.fork (.fork (.fork (.done [151,212,1243])
(.done [1126,1284]))
(.done [1126,1118,1376,861]))
(.fork (.fork (.done [536,496,900])
(.done [1126,1284,995,1516,448]))
(.done [816,1444,1243]))))))
private theorem test640d12 : verify pool buyer (upper buyer) 640 12 path640d12=true := by decide +kernel
theorem proof640d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 640 (2^12) :=
  NativeUpperPathAPI.sound inv fund test640d12
private def path2688d12 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [1126,623,938])
(.done [1485,938]))
(.fork (.fork (.done [766,1284,995,933,448])
(.done [1126,1003,1169]))
(.done [1271,807,1284])))
(.fork (.done [1485,938])
(.done [1212,505,623,938])))
(.fork (.done [1485,938])
(.done [1212,505,623,938])))
(.done [1212,505,578,392]))
(.done [1212,505,990,843,999]))
private theorem test2688d12 : verify pool buyer (upper buyer) 2688 12 path2688d12=true := by decide +kernel
theorem proof2688d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2688 (2^12) :=
  NativeUpperPathAPI.sound inv fund test2688d12
private def path1664d12 : Tree := (.done [1378,990,843,1284,1327,1482])
private theorem test1664d12 : verify pool buyer (upper buyer) 1664 12 path1664d12=true := by decide +kernel
theorem proof1664d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1664 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1664d12
private def path3712d14 : Tree := (.fork (.fork (.fork (.fork (.done [349,999])
(.done [1468,995]))
(.done [1468,995,502]))
(.done [1121,1471,1284,995,1137]))
(.fork (.done [1485,979])
(.done [1378,623,979])))
private theorem test3712d14 : verify pool buyer (upper buyer) 3712 14 path3712d14=true := by decide +kernel
theorem proof3712d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3712 (2^14) :=
  NativeUpperPathAPI.sound inv fund test3712d14
private def path11904d14 : Tree := (.fork (.fork (.fork (.done [1212,990,843,1463,379,1137])
(.fork (.fork (.done [956,1192])
(.done [1441,1118]))
(.done [1378,726])))
(.done [956,588,479,999]))
(.fork (.fork (.fork (.done [956,393,1413])
(.done [956,431,567,999]))
(.done [956,1192,208]))
(.fork (.done [1250,999])
(.fork (.done [1250,571,1482])
(.fork (.done [1250,997,1323,1482])
(.done [326,866,380]))))))
private theorem test11904d14 : verify pool buyer (upper buyer) 11904 14 path11904d14=true := by decide +kernel
theorem proof11904d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 11904 (2^14) :=
  NativeUpperPathAPI.sound inv fund test11904d14
private def path7808d14 : Tree := (.fork (.done [1378,578,440,1519])
(.fork (.fork (.done [816,1192,1118,70])
(.fork (.fork (.done [956,571,448])
(.done [1468,208,284]))
(.fork (.done [956,1284,995])
(.done [956,149,999]))))
(.fork (.fork (.done [956,1118,1548])
(.done [1246,939]))
(.fork (.fork (.fork (.done [956,1118,70])
(.done [1485]))
(.done [700,488,1463,636,979]))
(.fork (.done [1485])
(.done [1468,1548]))))))
private theorem test7808d14 : verify pool buyer (upper buyer) 7808 14 path7808d14=true := by decide +kernel
theorem proof7808d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7808 (2^14) :=
  NativeUpperPathAPI.sound inv fund test7808d14
end CollatzConjecture.ProfileFirst21Forest

namespace CollatzConjecture.ProfileFirst21Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open ProfileFirst21Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path16000d14 : Tree := (.fork (.fork (.done [956,393,1544,502])
(.done [956,393,440,1519]))
(.fork (.fork (.done [1271,393,440,1519])
(.done [1271,393,1544,1516,448]))
(.fork (.fork (.done [1126,578,440,1519])
(.fork (.done [1126,488,1463,121,1482])
(.fork (.fork (.done [816,1243,724])
(.done [816,578,1544,502]))
(.done [816,997,1325]))))
(.done [1468,566,127,1375]))))
private theorem test16000d14 : verify pool buyer (upper buyer) 16000 14 path16000d14=true := by decide +kernel
theorem proof16000d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 16000 (2^14) :=
  NativeUpperPathAPI.sound inv fund test16000d14
private def path384d9 : Tree := (.done [326,203,434,597,377,974,433,1284,448])
private theorem test384d9 : verify pool buyer (upper buyer) 384 9 path384d9=true := by decide +kernel
theorem proof384d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 384 (2^9) :=
  NativeUpperPathAPI.sound inv fund test384d9
private def path64d8 : Tree := (.fork (.done [832,908,773,1358,976,448])
(.fork (.done [832,908,773,1358,433,1284,448])
(.done [654,1378,1096,1284,448])))
private theorem test64d8 : verify pool buyer (upper buyer) 64 8 path64d8=true := by decide +kernel
theorem proof64d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 64 (2^8) :=
  NativeUpperPathAPI.sound inv fund test64d8
private def path192d10 : Tree := (.fork (.fork (.done [832,326,1523,990,843,1033,629,1161])
(.fork (.done [1299,578,258,574])
(.fork (.done [832,1126,1118,392,1161])
(.done [832,1126,1033,1161]))))
(.fork (.done [1299,1313,433,1136,633])
(.fork (.fork (.fork (.done [832,1126,1075,939])
(.done [832,326,578,1548]))
(.done [832,326,605,1196,234,997,448]))
(.done [832,326,605,999,1033,629,1161]))))
private theorem test192d10 : verify pool buyer (upper buyer) 192 10 path192d10=true := by decide +kernel
theorem proof192d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 192 (2^10) :=
  NativeUpperPathAPI.sound inv fund test192d10
private def path704d11 : Tree := (.fork (.done [730,1378,1358,976,1033,448])
(.fork (.fork (.fork (.fork (.done [832,870,1074,448])
(.done [832,870,1284,448]))
(.fork (.done [832,870,939])
(.done [832,870,939,448])))
(.done [832,870,1196,448]))
(.done [730,1113,578,1413])))
private theorem test704d11 : verify pool buyer (upper buyer) 704 11 path704d11=true := by decide +kernel
theorem proof704d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 704 (2^11) :=
  NativeUpperPathAPI.sound inv fund test704d11
private def path1728d11 : Tree := (.fork (.done [730,1113,1118,1413])
(.fork (.done [730,1378,1096,1284,1033,448])
(.fork (.fork (.done [730,1113,623])
(.fork (.done [730,1050,1304,1483,448])
(.done [1271,698,1284,997,448])))
(.fork (.done [1271,237,472,1483,448])
(.fork (.fork (.fork (.fork (.done [1271,1136,1288,1161])
(.fork (.done [730,1050,448])
(.done [1299,623])))
(.fork (.done [1299,623])
(.done [730,1050,448])))
(.fork (.done [730,1050,448])
(.done [1299,623])))
(.fork (.done [1299,623])
(.done [730,1050,448])))))))
private theorem test1728d11 : verify pool buyer (upper buyer) 1728 11 path1728d11=true := by decide +kernel
theorem proof1728d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1728 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1728d11
private def path448d9 : Tree := (.fork (.fork (.done [832,1126,1483,234,997,448])
(.fork (.done [832,326,1416,258])
(.fork (.done [832,203,488,999,259])
(.fork (.done [1299,1214,1468])
(.done [1020,955,1050])))))
(.fork (.fork (.done [832,1113,142,963])
(.fork (.done [1494,1105,1418])
(.fork (.fork (.done [1494,1105,1096])
(.fork (.done [329,1074])
(.done [832,1126])))
(.done [1271,623,938]))))
(.fork (.fork (.done [832,1126,1284])
(.done [832,326,1416,1267]))
(.fork (.done [832,908,773,578])
(.done [730,1378,1488,473,1483,234,997,448])))))
private theorem test448d9 : verify pool buyer (upper buyer) 448 9 path448d9=true := by decide +kernel
theorem proof448d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 448 (2^9) :=
  NativeUpperPathAPI.sound inv fund test448d9
private def path32d7 : Tree := (.fork (.fork (.fork (.fork (.done [832,908,773,1284])
(.fork (.fork (.done [967,1313,1232,1323,448])
(.done [967,1313,1033,448]))
(.done [832,326,1218,839,1451,1093,259])))
(.done [832,908,773,304,1059]))
(.fork (.done [832,908,773,1284])
(.fork (.done [832,202,967,304,1059])
(.fork (.fork (.done [956,473,61])
(.fork (.done [832,1126])
(.done [813,1018,1307])))
(.done [1299,1214,1218,1232,1517,1482])))))
(.fork (.done [766,288,607,1050,1284,1482])
(.fork (.done [1130,475,1468])
(.fork (.done [1048,1378,488])
(.done [326,1050,1284,1232,448])))))
private theorem test32d7 : verify pool buyer (upper buyer) 32 7 path32d7=true := by decide +kernel
theorem proof32d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 32 (2^7) :=
  NativeUpperPathAPI.sound inv fund test32d7
private def path96d7 : Tree := (.fork (.fork (.done [1130,475,908,895,594,719,774,1038,1027,709,377,974,433,1284,448])
(.done [832,908,773,966,1050,1032,448]))
(.fork (.done [832,326,1050,1284,448])
(.done [1299,1336,1284,448])))
private theorem test96d7 : verify pool buyer (upper buyer) 96 7 path96d7=true := by decide +kernel
theorem proof96d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 96 (2^7) :=
  NativeUpperPathAPI.sound inv fund test96d7
private def path16d6 : Tree := (.fork (.fork (.fork (.done [1271,1481,1308,745,1118])
(.fork (.done [1271,1050])
(.done [1271,1113,967])))
(.fork (.done [1299,330,847,1413,22])
(.done [1299,349,488,1466,623,1331,1454,324,1161])))
(.fork (.done [1130,908,773,1313,430,393,1413,22])
(.fork (.fork (.fork (.done [730,349,498,751,687,1161])
(.done [1271,1492,349,498,751,1032,571,1161]))
(.fork (.done [1271,746,851,665,448])
(.fork (.fork (.done [730,349,330,847,258])
(.done [1271,1492,1468,1119,258]))
(.done [766,746,851,665,571,1161]))))
(.fork (.done [1271,348,1416,347,258])
(.done [1126,623,1331,1454,324,1032,448])))))
private theorem test16d6 : verify pool buyer (upper buyer) 16 6 path16d6=true := by decide +kernel
theorem proof16d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 16 (2^6) :=
  NativeUpperPathAPI.sound inv fund test16d6
private def path48d7 : Tree := (.fork (.done [832,908,773,1050,1075])
(.done [832,908,773,1113,967]))
private theorem test48d7 : verify pool buyer (upper buyer) 48 7 path48d7=true := by decide +kernel
theorem proof48d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 48 (2^7) :=
  NativeUpperPathAPI.sound inv fund test48d7
private def path112d7 : Tree := (.fork (.fork (.fork (.done [832,908,773,1050,1075])
(.done [916,1418]))
(.fork (.fork (.fork (.fork (.fork (.done [1037,543,1050,1041])
(.done [1271,1341,1418]))
(.fork (.fork (.done [291,1028,623,938])
(.done [320,652,1113,938]))
(.fork (.done [1271,1341,1418])
(.done [832,321,1050,1041]))))
(.done [1348,985,1050,1041,1032,220,1288,993,448]))
(.fork (.done [1271,1341,1418])
(.done [832,1346,1050,1041])))
(.fork (.done [766,1050,1041])
(.done [1299,1523,1418]))))
(.fork (.done [832,908,773,1113,967])
(.done [832,908,773,1050,1075])))
private theorem test112d7 : verify pool buyer (upper buyer) 112 7 path112d7=true := by decide +kernel
theorem proof112d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 112 (2^7) :=
  NativeUpperPathAPI.sound inv fund test112d7
end CollatzConjecture.ProfileFirst21Forest

namespace CollatzConjecture.ProfileFirst21Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open ProfileFirst21Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path8d7 : Tree := (.fork (.fork (.done [832,1126,578,440])
(.fork (.done [832,1126,1481,334])
(.done [832,1126,1113,967,623])))
(.done [1271,1522,1278,742,294,623,1331,1413]))
private theorem test8d7 : verify pool buyer (upper buyer) 8 7 path8d7=true := by decide +kernel
theorem proof8d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 8 (2^7) :=
  NativeUpperPathAPI.sound inv fund test8d7
private def path72d11 : Tree := (.done [832,1126,1113,1284,1232,221,995,602,1161])
private theorem test72d11 : verify pool buyer (upper buyer) 72 11 path72d11=true := by decide +kernel
theorem proof72d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 72 (2^11) :=
  NativeUpperPathAPI.sound inv fund test72d11
private def path1096d12 : Tree := (.fork (.fork (.fork (.fork (.done [965,1284,602,292,155,1161])
(.fork (.fork (.done [965,1284,1519])
(.done [965,1118,1376]))
(.fork (.fork (.done [965,1118,1376])
(.done [832,1126,1519]))
(.done [965,1284,1232,1482,630,1161]))))
(.fork (.done [916,1118,1376])
(.done [965,1284,1519])))
(.done [965,1284,1033,16,1161]))
(.fork (.done [834,488,578,440,1519])
(.fork (.done [832,1126,1418,1322,633])
(.fork (.fork (.done [1271,138,578,440])
(.done [1271,138,1284,1196]))
(.fork (.done [832,1380,1358,1081,16,1161])
(.fork (.done [956,1196])
(.done [1271,578,440])))))))
private theorem test1096d12 : verify pool buyer (upper buyer) 1096 12 path1096d12=true := by decide +kernel
theorem proof1096d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1096 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1096d12
private def path3144d12 : Tree := (.done [1302,488,1331,1413])
private theorem test3144d12 : verify pool buyer (upper buyer) 3144 12 path3144d12=true := by decide +kernel
theorem proof3144d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3144 (2^12) :=
  NativeUpperPathAPI.sound inv fund test3144d12
private def path584d13 : Tree := (.done [956,1336,1284,602,1161])
private theorem test584d13 : verify pool buyer (upper buyer) 584 13 path584d13=true := by decide +kernel
theorem proof584d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 584 (2^13) :=
  NativeUpperPathAPI.sound inv fund test584d13
private def path4680d14 : Tree := (.fork (.done [1271,605,980,1033,448])
(.fork (.done [1302,61,1232,160,633])
(.fork (.done [1271,921,868,1232,1086,448])
(.fork (.done [832,1485])
(.done [1271,1490,1331,1413])))))
private theorem test4680d14 : verify pool buyer (upper buyer) 4680 14 path4680d14=true := by decide +kernel
theorem proof4680d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4680 (2^14) :=
  NativeUpperPathAPI.sound inv fund test4680d14
private def path12872d15 : Tree := (.fork (.done [61,994,448])
(.fork (.fork (.fork (.done [1243,1376])
(.done [1271,605,999,565]))
(.done [965,1033,1086,633]))
(.fork (.fork (.fork (.done [488,110])
(.done [61,1157]))
(.fork (.fork (.done [965,1157])
(.done [488,110]))
(.fork (.done [1243,997,448])
(.fork (.fork (.done [797,999])
(.done [965,1157]))
(.done [832,605,1167])))))
(.done [1243,999,565]))))
private theorem test12872d15 : verify pool buyer (upper buyer) 12872 15 path12872d15=true := by decide +kernel
theorem proof12872d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12872 (2^15) :=
  NativeUpperPathAPI.sound inv fund test12872d15
private def path29256d15 : Tree := (.fork (.fork (.done [766,963,1232,207,563])
(.fork (.fork (.fork (.fork (.done [832,1126,578,440,1519])
(.done [956,999,855,563]))
(.done [956,1156,1516,855,130,12,563]))
(.done [1302,1134,479,551,563]))
(.done [1246,287,994,448])))
(.done [1438,963,1232,1086,633]))
private theorem test29256d15 : verify pool buyer (upper buyer) 29256 15 path29256d15=true := by decide +kernel
theorem proof29256d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 29256 (2^15) :=
  NativeUpperPathAPI.sound inv fund test29256d15
private def path2632d12 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1271,967,999])
(.done [1271,1305]))
(.done [832,1380,602,1161]))
(.fork (.fork (.fork (.done [1271,1182,602,1161])
(.fork (.done [766,963,1118,1414])
(.done [916,578,440])))
(.done [766,967,1292,761]))
(.fork (.done [766,602,1161])
(.done [916,1000,1238]))))
(.done [832,1380,578,440,978]))
(.fork (.done [832,1380,1284,602,1161])
(.fork (.done [1271,963])
(.done [1271,967,999]))))
private theorem test2632d12 : verify pool buyer (upper buyer) 2632 12 path2632d12=true := by decide +kernel
theorem proof2632d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2632 (2^12) :=
  NativeUpperPathAPI.sound inv fund test2632d12
private def path1608d11 : Tree := (.done [956,472,1336,1331,1413])
private theorem test1608d11 : verify pool buyer (upper buyer) 1608 11 path1608d11=true := by decide +kernel
theorem proof1608d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1608 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1608d11
private def path328d9 : Tree := (.fork (.done [832,1126,1113,967,1331,1413])
(.fork (.fork (.fork (.fork (.done [1271,488,963])
(.done [1271,967,1331,1164]))
(.done [1271,967,1331,1164,70]))
(.done [1271,1112,578,440]))
(.done [1299,740,488,578,440,1519])))
private theorem test328d9 : verify pool buyer (upper buyer) 328 9 path328d9=true := by decide +kernel
theorem proof328d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 328 (2^9) :=
  NativeUpperPathAPI.sound inv fund test328d9
private def path200d10 : Tree := (.fork (.fork (.fork (.done [956,470])
(.done [832,1126,1218]))
(.fork (.done [832,1126,1466,1167,277])
(.fork (.done [832,1126,1313,430])
(.done [956,470]))))
(.fork (.fork (.done [832,1126,1313,393,1413,23,630,293,1161])
(.done [832,1126,1052,393,1164,71]))
(.fork (.fork (.fork (.done [832,1126,1033,1323])
(.done [832,1380,1331,1164,71]))
(.done [832,1126,1033,1085,448]))
(.fork (.done [1271,349,967,1331,1164,71])
(.fork (.done [832,1126,1033,1137])
(.done [1271,866,1167,277]))))))
private theorem test200d10 : verify pool buyer (upper buyer) 200 10 path200d10=true := by decide +kernel
theorem proof200d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 200 (2^10) :=
  NativeUpperPathAPI.sound inv fund test200d10
private def path712d11 : Tree := (.fork (.fork (.fork (.done [956,470,1292,761])
(.done [956,470,623,1331,1164,71,1520]))
(.fork (.done [1498,967,1238])
(.fork (.fork (.fork (.done [956,1118])
(.done [1271,1481]))
(.done [1271,866]))
(.fork (.done [1498,967])
(.done [1271,1481])))))
(.fork (.done [832,1126,788,479,1238])
(.done [832,1126,1334,942,1487,1033,1137])))
private theorem test712d11 : verify pool buyer (upper buyer) 712 11 path712d11=true := by decide +kernel
theorem proof712d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 712 (2^11) :=
  NativeUpperPathAPI.sound inv fund test712d11
private def path1736d11 : Tree := (.fork (.fork (.done [832,1126,1113,967,1292,761])
(.fork (.fork (.fork (.done [1271,950,645,687,603,1482])
(.done [1271,690]))
(.fork (.done [1299,788,479,1376,1137])
(.done [1299,1466])))
(.done [832,506,967,1118,551,995,602,1161])))
(.done [956,470,623,1232,221,995,1085,448]))
private theorem test1736d11 : verify pool buyer (upper buyer) 1736 11 path1736d11=true := by decide +kernel
theorem proof1736d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1736 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1736d11
private def path456d9 : Tree := (.done [1378,488,1113,967,623,1331,1413])
private theorem test456d9 : verify pool buyer (upper buyer) 456 9 path456d9=true := by decide +kernel
theorem proof456d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 456 (2^9) :=
  NativeUpperPathAPI.sound inv fund test456d9
private def path40d6 : Tree := (.fork (.fork (.done [832,1378,1113,967,578,1413])
(.done [1271,488,578,1413]))
(.fork (.done [832,1126,1481,334,1152,840,1032])
(.done [475,908,773,623])))
private theorem test40d6 : verify pool buyer (upper buyer) 40 6 path40d6=true := by decide +kernel
theorem proof40d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 40 (2^6) :=
  NativeUpperPathAPI.sound inv fund test40d6
end CollatzConjecture.ProfileFirst21Forest

namespace CollatzConjecture.ProfileFirst21Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open ProfileFirst21Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path24d8 : Tree := (.fork (.fork (.done [1271,202,1050,1136,633])
(.fork (.done [1271,908,773,1322,448])
(.fork (.done [1271,1416,1238])
(.done [813,1018,1149]))))
(.fork (.done [832,816,1468,1358,687,1284,220,448])
(.done [832,816,1468,1432,1054,220,448])))
private theorem test24d8 : verify pool buyer (upper buyer) 24 8 path24d8=true := by decide +kernel
theorem proof24d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 24 (2^8) :=
  NativeUpperPathAPI.sound inv fund test24d8
private def path152d10 : Tree := (.fork (.done [1271,1416,579,623,1136,161,1086,633])
(.fork (.fork (.fork (.done [1271,1416,1376,283])
(.fork (.done [1380,1052,1483,1326,1086,633])
(.fork (.done [816,1152,840,1032])
(.done [1380,578,1413]))))
(.fork (.done [1271,1416,1330,1516,448])
(.done [816,1050,393,1413])))
(.fork (.done [1380,623,1516,448])
(.done [816,1050,393,1413]))))
private theorem test152d10 : verify pool buyer (upper buyer) 152 10 path152d10=true := by decide +kernel
theorem proof152d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 152 (2^10) :=
  NativeUpperPathAPI.sound inv fund test152d10
private def path664d10 : Tree := (.fork (.fork (.done [326,1152,840,1032,220,448])
(.done [1126,1305,220,448]))
(.fork (.fork (.fork (.done [1126,470,623,858,386,503,220,448])
(.fork (.done [1126,1136,633])
(.done [1494,1136,448])))
(.fork (.done [326,1481,220,448])
(.done [326,1152,840,1284,220,448])))
(.fork (.done [1271,1152,840,1284,220,448])
(.done [1271,1481,220,448]))))
private theorem test664d10 : verify pool buyer (upper buyer) 664 10 path664d10=true := by decide +kernel
theorem proof664d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 664 (2^10) :=
  NativeUpperPathAPI.sound inv fund test664d10
private def path408d9 : Tree := (.done [1130,475,908,773,578,1413,1136,633])
private theorem test408d9 : verify pool buyer (upper buyer) 408 9 path408d9=true := by decide +kernel
theorem proof408d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 408 (2^9) :=
  NativeUpperPathAPI.sound inv fund test408d9
private def path88d11 : Tree := (.fork (.done [1302,773,1050,1285,448])
(.done [1302,773,1118,1376]))
private theorem test88d11 : verify pool buyer (upper buyer) 88 11 path88d11=true := by decide +kernel
theorem proof88d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 88 (2^11) :=
  NativeUpperPathAPI.sound inv fund test88d11
private def path1112d16 : Tree := (.done [965,472,687,448])
private theorem test1112d16 : verify pool buyer (upper buyer) 1112 16 path1112d16=true := by decide +kernel
theorem proof1112d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1112 (2^16) :=
  NativeUpperPathAPI.sound inv fund test1112d16
private def path33880d19 : Tree := (.done [832,1380,1285,1087,448])
private theorem test33880d19 : verify pool buyer (upper buyer) 33880 19 path33880d19=true := by decide +kernel
theorem proof33880d19 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 33880 (2^19) :=
  NativeUpperPathAPI.sound inv fund test33880d19
private def path296024d21 : Tree := (.fork (.done [1271,605,551,993,995,563])
(.fork (.fork (.fork (.fork (.done [540,1458])
(.done [965,1515,50,563]))
(.done [1271,605,1058,245,199,1161]))
(.done [813,1512,155,1161]))
(.fork (.done [1271,605,1058,245,199,1161])
(.fork (.fork (.done [832,773,1236])
(.fork (.done [1271,605,270,563])
(.done [813,1512,155,1161])))
(.done [1271,605,551,132,53,996,448])))))
private theorem test296024d21 : verify pool buyer (upper buyer) 296024 21 path296024d21=true := by decide +kernel
theorem proof296024d21 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 296024 (2^21) :=
  NativeUpperPathAPI.sound inv fund test296024d21
private def path1344600d21 : Tree := (.fork (.done [813,1512,155,1161])
(.fork (.fork (.fork (.done [832,1478,1194,933,563])
(.fork (.done [832,326,687])
(.fork (.done [832,582,687,1543,448])
(.done [832,1336,858,759,360,448]))))
(.done [1271,1416,858,759,360,514]))
(.done [832,1478,1194,993,995,563])))
private theorem test1344600d21 : verify pool buyer (upper buyer) 1344600 21 path1344600d21=true := by decide +kernel
theorem proof1344600d21 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1344600 (2^21) :=
  NativeUpperPathAPI.sound inv fund test1344600d21
private def path820312d20 : Tree := (.fork (.done [1271,642,246,563])
(.fork (.fork (.done [1271,605,551,448])
(.done [1271,605,1483,448]))
(.fork (.fork (.done [832,1126,1262,563])
(.done [832,195,551,448]))
(.fork (.done [832,470,1062,996,448])
(.done [832,1126,1486,899,164])))))
private theorem test820312d20 : verify pool buyer (upper buyer) 820312 20 path820312d20=true := by decide +kernel
theorem proof820312d20 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 820312 (2^20) :=
  NativeUpperPathAPI.sound inv fund test820312d20
private def path164952d18 : Tree := (.done [1271,690,1377,551,563])
private theorem test164952d18 : verify pool buyer (upper buyer) 164952 18 path164952d18=true := by decide +kernel
theorem proof164952d18 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 164952 (2^18) :=
  NativeUpperPathAPI.sound inv fund test164952d18
private def path99416d17 : Tree := (.done [1132,202,939,858,759,360,514])
private theorem test99416d17 : verify pool buyer (upper buyer) 99416 17 path99416d17=true := by decide +kernel
theorem proof99416d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 99416 (2^17) :=
  NativeUpperPathAPI.sound inv fund test99416d17
private def path17496d15 : Tree := (.fork (.fork (.fork (.done [1299,687,448])
(.fork (.done [832,1380,1196])
(.fork (.done [832,1380,1062,563])
(.fork (.done [832,1468,1322,221,571,1194,563])
(.done [832,1380,1033,1194,563])))))
(.fork (.done [832,1380,1196])
(.fork (.fork (.fork (.done [832,1380,1062,932,563])
(.done [1271,687,1087,633]))
(.fork (.fork (.done [1271,687,514])
(.done [832,1380,939,1328,514]))
(.fork (.done [965,1062,754,221,571,1194,563])
(.done [965,1062,932,563]))))
(.done [1271,687,448]))))
(.fork (.done [832,1468,1483,360,514])
(.done [832,470,1196])))
private theorem test17496d15 : verify pool buyer (upper buyer) 17496 15 path17496d15=true := by decide +kernel
theorem proof17496d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 17496 (2^15) :=
  NativeUpperPathAPI.sound inv fund test17496d15
private def path9304d14 : Tree := (.fork (.fork (.fork (.done [832,1380,1505,1516,1325])
(.done [832,1380,1118,551,563]))
(.done [832,1380,939,858,759,360,514]))
(.done [654,421,470,1285,448]))
private theorem test9304d14 : verify pool buyer (upper buyer) 9304 14 path9304d14=true := by decide +kernel
theorem proof9304d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 9304 (2^14) :=
  NativeUpperPathAPI.sound inv fund test9304d14
private def path5208d13 : Tree := (.done [832,1468,1408,48,975,1376])
private theorem test5208d13 : verify pool buyer (upper buyer) 5208 13 path5208d13=true := by decide +kernel
theorem proof5208d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5208 (2^13) :=
  NativeUpperPathAPI.sound inv fund test5208d13
private def path3160d12 : Tree := (.fork (.done [151,470,1285,448])
(.fork (.done [832,816,470,1118,1376])
(.fork (.fork (.done [470,1118,551,563])
(.done [1271,1416,1330,564,1483,448]))
(.fork (.fork (.done [832,1490,1196,1483,514])
(.done [832,1490,1118,551,563]))
(.fork (.fork (.done [470,1118,551,563])
(.done [1271,1198,1481,570,220,633]))
(.fork (.done [832,1126,1170,1056,779,633])
(.done [1299,1118,23])))))))
private theorem test3160d12 : verify pool buyer (upper buyer) 3160 12 path3160d12=true := by decide +kernel
theorem proof3160d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3160 (2^12) :=
  NativeUpperPathAPI.sound inv fund test3160d12
private def path600d13 : Tree := (.fork (.fork (.done [1246,1285,221,63,1161])
(.fork (.fork (.done [1246,1118,1376])
(.done [1246,1316,1161]))
(.fork (.fork (.done [1246,1481,630,1161])
(.done [1246,1118,1376]))
(.fork (.fork (.done [1246,1118,1376])
(.fork (.done [1246,1316,1161])
(.done [1299,1437,630,1161])))
(.done [1246,1481,1136,1325])))))
(.fork (.fork (.fork (.done [1271,950,1118,1519])
(.fork (.done [326,1055,994,563])
(.done [1271,1418,70,979])))
(.done [1271,950,1285,221,63,1161]))
(.fork (.done [1271,470,939,1519])
(.fork (.done [1126,939,1331,1413])
(.done [1271,1051,1285])))))
private theorem test600d13 : verify pool buyer (upper buyer) 600 13 path600d13=true := by decide +kernel
theorem proof600d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 600 (2^13) :=
  NativeUpperPathAPI.sound inv fund test600d13
end CollatzConjecture.ProfileFirst21Forest
