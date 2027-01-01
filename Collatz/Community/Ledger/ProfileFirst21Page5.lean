import Collatz.Community.Ledger.ProfileFirst21Forms
namespace CollatzConjecture.ProfileFirst21Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open ProfileFirst21Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path2020d13 : Tree := (.fork (.done [1271,1305,1033,628,1159,1541,1161])
(.fork (.fork (.done [1271,578,1196,1516,414,448])
(.fork (.fork (.done [832,1441,1118,570,602,753,18,1541,1161])
(.done [1271,578,1196]))
(.fork (.done [1271,1358,448])
(.done [1271,1358,1289,448]))))
(.fork (.fork (.done [1299,690,220,414,448])
(.done [832,1441,1060,18,1541,1161]))
(.done [1271,623,1033]))))
private theorem test2020d13 : verify pool buyer (upper buyer) 2020 13 path2020d13=true := by decide +kernel
theorem proof2020d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2020 (2^13) :=
  NativeUpperPathAPI.sound inv fund test2020d13
private def path6116d14 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [1271,1358,18,1541,1161])
(.done [1271,1358,1516]))
(.fork (.done [1212,738,467])
(.done [1212,1060,1161])))
(.fork (.done [1212,1033,570,448])
(.done [1212,1060,1161])))
(.fork (.done [1271,1305,738,467])
(.done [1271,1358,266,1159,1541,1161])))
(.fork (.done [832,1485,630,628,1159,1541,1161])
(.done [1271,1358,18,1541,1161])))
(.fork (.done [1271,1313,973,1511,18,1541,1161])
(.done [1271,1313,973,1511,1159,1541,1161])))
private theorem test6116d14 : verify pool buyer (upper buyer) 6116 14 path6116d14=true := by decide +kernel
theorem proof6116d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6116 (2^14) :=
  NativeUpperPathAPI.sound inv fund test6116d14
private def path14308d14 : Tree := (.fork (.fork (.fork (.done [1271,418,1060,1159,1541,1161])
(.done [832,429,628,1159,1541,1161]))
(.fork (.fork (.done [1271,429,631,1136,633])
(.done [1271,429,570,855,633]))
(.done [1271,1305,1118,1330,1518,441,1544,360,514])))
(.done [1271,623,1060,18,1541,1161]))
private theorem test14308d14 : verify pool buyer (upper buyer) 14308 14 path14308d14=true := by decide +kernel
theorem proof14308d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 14308 (2^14) :=
  NativeUpperPathAPI.sound inv fund test14308d14
private def path4068d12 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1299,866,220,1288,1161])
(.done [832,878,1033,570,602,17,1161]))
(.done [1271,578,1196,1058,342,18,1541,1161]))
(.done [1299,866,220,633]))
(.done [1271,578,1196]))
(.done [1271,623,1285,1511,1159,1541,1161]))
private theorem test4068d12 : verify pool buyer (upper buyer) 4068 12 path4068d12=true := by decide +kernel
theorem proof4068d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4068 (2^12) :=
  NativeUpperPathAPI.sound inv fund test4068d12
private def path20d7 : Tree := (.fork (.done [832,1126,489,1218,684,1118,551,992,1289,448])
(.fork (.fork (.done [832,1126,496,974,992,1289,448])
(.fork (.done [1378,488,1285,448])
(.done [1378,488,1285,975,1196,448])))
(.done [832,1126,195,1436,488,1285,1161])))
private theorem test20d7 : verify pool buyer (upper buyer) 20 7 path20d7=true := by decide +kernel
theorem proof20d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 20 (2^7) :=
  NativeUpperPathAPI.sound inv fund test20d7
private def path84d9 : Tree := (.done [832,1126,1313,1459,687,1232,448])
private theorem test84d9 : verify pool buyer (upper buyer) 84 9 path84d9=true := by decide +kernel
theorem proof84d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 84 (2^9) :=
  NativeUpperPathAPI.sound inv fund test84d9
private def path340d10 : Tree := (.fork (.fork (.done [1299,740,967,1481,1161])
(.fork (.fork (.done [766,304,1059])
(.fork (.done [832,967,1118,551,933,754,220])
(.done [1271,1033,220])))
(.fork (.done [1271,1481,686,220,448])
(.fork (.done [832,967,1033,267,220])
(.done [1346,967,304,1059])))))
(.fork (.fork (.fork (.fork (.fork (.done [481,908,1118,1376])
(.done [481,908,1118,1376,448]))
(.done [1271,304,1159,1541,573,220,448]))
(.done [832,1485,345,551,933,220,448]))
(.done [402,1444,488,1481,1161]))
(.fork (.fork (.fork (.done [832,1126,686])
(.done [832,1126,1118,1413]))
(.done [1271,349,623]))
(.done [1271,349,1481,994,220,448]))))
private theorem test340d10 : verify pool buyer (upper buyer) 340 10 path340d10=true := by decide +kernel
theorem proof340d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 340 (2^10) :=
  NativeUpperPathAPI.sound inv fund test340d10
private def path852d10 : Tree := (.done [916,645,967,1118,551,992,1289,448])
private theorem test852d10 : verify pool buyer (upper buyer) 852 10 path852d10=true := by decide +kernel
theorem proof852d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 852 (2^10) :=
  NativeUpperPathAPI.sound inv fund test852d10
private def path212d8 : Tree := (.done [1378,488,578,392,737,1161])
private theorem test212d8 : verify pool buyer (upper buyer) 212 8 path212d8=true := by decide +kernel
theorem proof212d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 212 (2^8) :=
  NativeUpperPathAPI.sound inv fund test212d8
private def path52d8 : Tree := (.fork (.fork (.done [832,1126,623])
(.done [832,1126,304,1059,1285]))
(.done [832,1126,1358,687,1288,1161]))
private theorem test52d8 : verify pool buyer (upper buyer) 52 8 path52d8=true := by decide +kernel
theorem proof52d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 52 (2^8) :=
  NativeUpperPathAPI.sound inv fund test52d8
private def path180d13 : Tree := (.fork (.done [832,1126,630,1161])
(.fork (.fork (.done [904,1118,1376,1091])
(.fork (.fork (.done [540,1481,628,107,17,1161])
(.fork (.done [540,1481,628,570,448])
(.done [1126,1313,1161])))
(.fork (.done [832,1126,1313,1161])
(.fork (.fork (.done [1271,975,1236,448])
(.fork (.fork (.done [832,652,448])
(.done [832,1485,448]))
(.done [832,1485,1548,448])))
(.done [832,1485,628,107,17,448])))))
(.done [832,1126,1033,379,448])))
private theorem test180d13 : verify pool buyer (upper buyer) 180 13 path180d13=true := by decide +kernel
theorem proof180d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 180 (2^13) :=
  NativeUpperPathAPI.sound inv fund test180d13
private def path4276d14 : Tree := (.fork (.fork (.done [904,1481,362,67,379,448])
(.fork (.done [1121,1196,67,379,448])
(.fork (.done [1380,1196,448])
(.fork (.done [1271,349,121,298,448])
(.done [1271,349,630,1161])))))
(.fork (.done [766,288,630,1161])
(.fork (.done [832,1126,1313,233,379,448])
(.done [1271,1285,379,448]))))
private theorem test4276d14 : verify pool buyer (upper buyer) 4276 14 path4276d14=true := by decide +kernel
theorem proof4276d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4276 (2^14) :=
  NativeUpperPathAPI.sound inv fund test4276d14
private def path12468d14 : Tree := (.fork (.done [832,1126,623,630,1161])
(.fork (.fork (.fork (.fork (.fork (.done [832,1481,630,448])
(.fork (.done [1246,1236,1091])
(.fork (.done [832,1485,1376])
(.done [832,1485,865,940]))))
(.fork (.done [1246,1236,1091])
(.fork (.done [832,1481,121,298,66,502])
(.done [1271,1416]))))
(.done [832,1485,1415,221,1161]))
(.fork (.fork (.done [1512,181,1161])
(.done [832,1118,1376]))
(.done [832,1481,630,448])))
(.fork (.done [1271,349,630,448])
(.fork (.done [832,1485])
(.done [1271,349,630])))))
private theorem test12468d14 : verify pool buyer (upper buyer) 12468 14 path12468d14=true := by decide +kernel
theorem proof12468d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12468 (2^14) :=
  NativeUpperPathAPI.sound inv fund test12468d14
private def path2228d12 : Tree := (.done [773,1358,687,1233,448])
private theorem test2228d12 : verify pool buyer (upper buyer) 2228 12 path2228d12=true := by decide +kernel
theorem proof2228d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2228 (2^12) :=
  NativeUpperPathAPI.sound inv fund test2228d12
private def path1204d11 : Tree := (.done [832,1126,304,1059,1033,1161])
private theorem test1204d11 : verify pool buyer (upper buyer) 1204 11 path1204d11=true := by decide +kernel
theorem proof1204d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1204 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1204d11
private def path692d10 : Tree := (.fork (.fork (.fork (.done [832,1485,978])
(.fork (.done [832,1126,623,258])
(.done [1271,349,630,570,1161])))
(.done [832,1126,966,1305,1033,1161]))
(.fork (.fork (.done [1271,866,70,1548])
(.fork (.done [832,1126,1033,1161])
(.done [1271,1118])))
(.fork (.fork (.done [1212,1285,992,1289])
(.done [1271,866,70,1548]))
(.done [832,1126,1033,1161]))))
private theorem test692d10 : verify pool buyer (upper buyer) 692 10 path692d10=true := by decide +kernel
theorem proof692d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 692 (2^10) :=
  NativeUpperPathAPI.sound inv fund test692d10
end CollatzConjecture.ProfileFirst21Forest

namespace CollatzConjecture.ProfileFirst21Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open ProfileFirst21Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path436d9 : Tree := (.fork (.fork (.fork (.done [1299,829,1481,1055])
(.done [832,1126,623]))
(.done [832,1126,1285,975,1196,514]))
(.done [832,1126,623,71,974,1161]))
private theorem test436d9 : verify pool buyer (upper buyer) 436 9 path436d9=true := by decide +kernel
theorem proof436d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 436 (2^9) :=
  NativeUpperPathAPI.sound inv fund test436d9
private def path116d9 : Tree := (.fork (.fork (.done [1378,488,1118,551,992,1161])
(.fork (.done [1378,488,1118,551,448])
(.fork (.done [1271,1416,551,995,1161])
(.fork (.done [832,488,1481,221,1161])
(.done [832,488,432,1161])))))
(.fork (.fork (.fork (.done [813,1018,992,1161])
(.fork (.done [813,1018,1196,514])
(.done [832,1126,1196,448])))
(.fork (.fork (.fork (.done [813,1275,623,221,571,1161])
(.done [813,1275,1481,992,1161]))
(.fork (.fork (.done [832,1126,1196,514])
(.done [832,1485,1165,551,221,571,1161]))
(.done [832,1126,630,73,106,17,1161])))
(.fork (.done [1130,1018,1033,571,1161])
(.done [1302,488,1118,551,992,1161]))))
(.done [1378,488,1118,551,448])))
private theorem test116d9 : verify pool buyer (upper buyer) 116 9 path116d9=true := by decide +kernel
theorem proof116d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 116 (2^9) :=
  NativeUpperPathAPI.sound inv fund test116d9
private def path372d10 : Tree := (.fork (.fork (.done [766,1481,448])
(.done [1378,488,1118,551,1232,448]))
(.fork (.fork (.done [845,1481,448])
(.done [845,1118,551,220,448]))
(.fork (.fork (.fork (.fork (.done [766,1481,448])
(.done [766,1481,220,448]))
(.done [1299,1481,220,930,357,144,1195,1161]))
(.fork (.done [766,1481,448])
(.done [766,1481,220,448])))
(.fork (.done [1271,787,1481,448])
(.done [1299,1481,220,448])))))
private theorem test372d10 : verify pool buyer (upper buyer) 372 10 path372d10=true := by decide +kernel
theorem proof372d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 372 (2^10) :=
  NativeUpperPathAPI.sound inv fund test372d10
private def path884d13 : Tree := (.fork (.fork (.fork (.fork (.done [671,1118,551,448])
(.done [671,1481,121,298,448]))
(.fork (.fork (.fork (.fork (.done [329,121,298,448])
(.done [1299,1233,448]))
(.fork (.fork (.done [832,1380,999,724])
(.done [1271,1313,753,17,1161]))
(.done [1212,432,571,196,59,1161])))
(.fork (.done [1271,690,551,448])
(.done [1271,138,121,298,448])))
(.fork (.done [832,326,1233,448])
(.done [1271,1481,121,298,448]))))
(.fork (.done [1271,138,121,298,448])
(.done [671,1118,551,448])))
(.fork (.done [671,1481,121,298,448])
(.done [671,1118,551,448])))
private theorem test884d13 : verify pool buyer (upper buyer) 884 13 path884d13=true := by decide +kernel
theorem proof884d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 884 (2^13) :=
  NativeUpperPathAPI.sound inv fund test884d13
private def path4980d13 : Tree := (.fork (.fork (.fork (.done [730,508,448])
(.done [953,1118,1330,448]))
(.fork (.fork (.done [730,508])
(.done [816,1118,1330]))
(.fork (.done [816,508,514])
(.done [1271,138,1463,514]))))
(.done [1126,195,176,121,298,448]))
private theorem test4980d13 : verify pool buyer (upper buyer) 4980 13 path4980d13=true := by decide +kernel
theorem proof4980d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4980 (2^13) :=
  NativeUpperPathAPI.sound inv fund test4980d13
private def path2932d12 : Tree := (.fork (.done [1378,1444,1118,551,1232,503,514])
(.done [832,1380,432,975,1236]))
private theorem test2932d12 : verify pool buyer (upper buyer) 2932 12 path2932d12=true := by decide +kernel
theorem proof2932d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2932 (2^12) :=
  NativeUpperPathAPI.sound inv fund test2932d12
private def path1908d14 : Tree := (.done [1271,349,432,975,1463])
private theorem test1908d14 : verify pool buyer (upper buyer) 1908 14 path1908d14=true := by decide +kernel
theorem proof1908d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1908 (2^14) :=
  NativeUpperPathAPI.sound inv fund test1908d14
private def path10100d14 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [654,623])
(.done [654,304]))
(.fork (.done [1378,1449,1521,82])
(.fork (.done [1360,1518])
(.done [832,1485,979]))))
(.done [1378,61,1288,1161]))
(.fork (.done [671,1300,304])
(.done [671,1300,623])))
(.fork (.done [832,1485])
(.done [813,1018,992,1161])))
(.fork (.fork (.done [671,1300,1118,1376])
(.fork (.fork (.done [813,1018,995,1161])
(.fork (.done [813,1018,444,1161])
(.done [832,666,1118,999,724])))
(.done [1348,1118,1330,930,357,1161])))
(.done [1494,1035,432,992,1161])))
private theorem test10100d14 : verify pool buyer (upper buyer) 10100 14 path10100d14=true := by decide +kernel
theorem proof10100d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 10100 (2^14) :=
  NativeUpperPathAPI.sound inv fund test10100d14
private def path6004d13 : Tree := (.done [1378,488,1118,551,448])
private theorem test6004d13 : verify pool buyer (upper buyer) 6004 13 path6004d13=true := by decide +kernel
theorem proof6004d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6004 (2^13) :=
  NativeUpperPathAPI.sound inv fund test6004d13
private def path3956d12 : Tree := (.fork (.fork (.done [1271,1416,440])
(.fork (.fork (.fork (.done [1299,623])
(.done [508]))
(.done [1299,1118,70]))
(.fork (.fork (.done [1441,1233,448])
(.fork (.done [1299,1118,1463])
(.done [1299,1118,70])))
(.done [1299,1118,974,571,1161]))))
(.fork (.done [1299,1118,551,448])
(.fork (.fork (.done [1378,788,479,1238])
(.fork (.done [1126,551])
(.done [1271,623])))
(.done [1299,1118,551,572,1161]))))
private theorem test3956d12 : verify pool buyer (upper buyer) 3956 12 path3956d12=true := by decide +kernel
theorem proof3956d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3956 (2^12) :=
  NativeUpperPathAPI.sound inv fund test3956d12
private def path244d10 : Tree := (.fork (.fork (.fork (.done [1388,508,1161])
(.done [832,816,1118,551,1161]))
(.done [1271,1416,1285,221,1161]))
(.fork (.fork (.done [1271,1416,500,26,1516,414,448])
(.done [1271,1416,939,441,1544,758,514]))
(.fork (.done [1271,1416,221,1161])
(.done [1378,1118,1376]))))
private theorem test244d10 : verify pool buyer (upper buyer) 244 10 path244d10=true := by decide +kernel
theorem proof244d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 244 (2^10) :=
  NativeUpperPathAPI.sound inv fund test244d10
private def path756d10 : Tree := (.fork (.fork (.done [1378,623,1518])
(.fork (.done [1271,1416,1330])
(.done [832,1126,496,1033])))
(.fork (.fork (.done [1271,690,939])
(.fork (.done [1378,578,1413,1033,803,414,448])
(.fork (.fork (.done [1378,623])
(.done [832,1126,1336,1033]))
(.fork (.done [1271,1416,551,1161])
(.done [1271,1358,1161])))))
(.fork (.done [832,1126,1336,1284,1033,803,414,448])
(.fork (.done [1271,1416,1330,1518])
(.fork (.done [832,1485])
(.done [1246,1284,630,753,17,1161]))))))
private theorem test756d10 : verify pool buyer (upper buyer) 756 10 path756d10=true := by decide +kernel
theorem proof756d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 756 (2^10) :=
  NativeUpperPathAPI.sound inv fund test756d10
end CollatzConjecture.ProfileFirst21Forest

namespace CollatzConjecture.ProfileFirst21Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open ProfileFirst21Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path500d9 : Tree := (.fork (.fork (.done [1378,488,1118,1330])
(.fork (.fork (.done [832,1126,1418])
(.done [813,908,1481]))
(.done [832,1126,1418,70,1549])))
(.fork (.fork (.done [832,1126,1418,974,448])
(.fork (.done [654,488,1118,1330])
(.fork (.done [1271,1416,258])
(.done [1126,470,1196,448]))))
(.fork (.done [1271,1416,1330])
(.fork (.done [1378,788,479,70])
(.done [1378,1437,1033,448])))))
private theorem test500d9 : verify pool buyer (upper buyer) 500 9 path500d9=true := by decide +kernel
theorem proof500d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 500 (2^9) :=
  NativeUpperPathAPI.sound inv fund test500d9
private def path12d5 : Tree := (.fork (.fork (.fork (.done [832,1126,827,963,1032,448])
(.done [832,1126,1218,684,1304,1429,1373,1032,448]))
(.done [832,1126,1432,1505,334,851,665,448]))
(.done [832,1126,578,440,1519,1331,1454,1227,1284,448]))
private theorem test12d5 : verify pool buyer (upper buyer) 12 5 path12d5=true := by decide +kernel
theorem proof12d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12 (2^5) :=
  NativeUpperPathAPI.sound inv fund test12d5
private def path28d6 : Tree := (.fork (.fork (.fork (.fork (.done [832,326,488,623,551,933,247])
(.done [1494,1141,578,440,1331,1413]))
(.fork (.fork (.done [402,1050,992,1289,448])
(.done [832,1126,1416,1413]))
(.done [1512,752,1161])))
(.fork (.done [1271,1492,1432,1505,1480,746,1225])
(.done [1271,1492,578,440,1331,1413])))
(.done [1212,505,1432,1505,1480,1118,1376]))
private theorem test28d6 : verify pool buyer (upper buyer) 28 6 path28d6=true := by decide +kernel
theorem proof28d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 28 (2^6) :=
  NativeUpperPathAPI.sound inv fund test28d6
private def path60d10 : Tree := (.fork (.done [1018,963,1118,1376])
(.fork (.fork (.done [1271,623,1196,448])
(.fork (.done [832,1378,1437,246,932,996,448])
(.done [1018,448])))
(.fork (.fork (.done [832,1126,623,1196,448])
(.fork (.done [832,203,16,1161])
(.fork (.fork (.done [1018])
(.done [1271,1416,1413]))
(.done [1271,1416,70,978]))))
(.fork (.done [1346,1437,16,1161])
(.fork (.done [1271,623,1196,448])
(.done [1346,1437,246,932,448]))))))
private theorem test60d10 : verify pool buyer (upper buyer) 60 10 path60d10=true := by decide +kernel
theorem proof60d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 60 (2^10) :=
  NativeUpperPathAPI.sound inv fund test60d10
private def path572d11 : Tree := (.done [1018,963,16,1161])
private theorem test572d11 : verify pool buyer (upper buyer) 572 11 path572d11=true := by decide +kernel
theorem proof572d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 572 (2^11) :=
  NativeUpperPathAPI.sound inv fund test572d11
private def path1596d15 : Tree := (.done [1271,479,1376])
private theorem test1596d15 : verify pool buyer (upper buyer) 1596 15 path1596d15=true := by decide +kernel
theorem proof1596d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1596 (2^15) :=
  NativeUpperPathAPI.sound inv fund test1596d15
private def path17980d17 : Tree := (.done [1271,479,1196,67,1326,10,234,448])
private theorem test17980d17 : verify pool buyer (upper buyer) 17980 17 path17980d17=true := by decide +kernel
theorem proof17980d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 17980 (2^17) :=
  NativeUpperPathAPI.sound inv fund test17980d17
private def path83516d18 : Tree := (.fork (.done [916,1463])
(.fork (.done [1271,630,293,174,1161])
(.fork (.done [1271,1033,854,995,563])
(.done [1271,479,551,563]))))
private theorem test83516d18 : verify pool buyer (upper buyer) 83516 18 path83516d18=true := by decide +kernel
theorem proof83516d18 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 83516 (2^18) :=
  NativeUpperPathAPI.sound inv fund test83516d18
private def path214588d19 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [832,1463,448])
(.done [1271,1058,448]))
(.done [832,696,858,1089]))
(.fork (.fork (.fork (.done [1271,866,854,633])
(.fork (.done [1271,1304,858,386])
(.done [1271,1304,1196,38,10])))
(.done [1271,1285,858,1089]))
(.fork (.done [1271,1033,854,633])
(.fork (.done [1271,630,106,174,1161])
(.done [1212,858,1089])))))
(.done [1271,1463]))
(.done [1271,1033,448]))
private theorem test214588d19 : verify pool buyer (upper buyer) 214588 19 path214588d19=true := by decide +kernel
theorem proof214588d19 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 214588 (2^19) :=
  NativeUpperPathAPI.sound inv fund test214588d19
private def path476732d19 : Tree := (.fork (.fork (.done [1271,1033,448])
(.fork (.done [1271,1233,131,1086,448])
(.fork (.done [1271,689,570,633])
(.done [1271,1055,1090,1326,633]))))
(.done [1271,1463]))
private theorem test476732d19 : verify pool buyer (upper buyer) 476732 19 path476732d19=true := by decide +kernel
theorem proof476732d19 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 476732 (2^19) :=
  NativeUpperPathAPI.sound inv fund test476732d19
private def path50748d16 : Tree := (.done [1018,1196,67,1516,414,633])
private theorem test50748d16 : verify pool buyer (upper buyer) 50748 16 path50748d16=true := by decide +kernel
theorem proof50748d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 50748 (2^16) :=
  NativeUpperPathAPI.sound inv fund test50748d16
private def path9788d15 : Tree := (.fork (.fork (.fork (.fork (.done [1271,866,1196,234,448])
(.fork (.done [1018,963,16,1161])
(.done [832,816,1060,1161])))
(.fork (.fork (.fork (.done [1033,633])
(.fork (.done [1441,1414,379,448])
(.done [916,496,234,448])))
(.fork (.done [832,1285,379,448])
(.done [1018,1119,234,448])))
(.fork (.done [916,1262,570,234,448])
(.done [544,1136,161,1516,414,448]))))
(.done [402,1285,11,448]))
(.done [832,816,479,1376]))
private theorem test9788d15 : verify pool buyer (upper buyer) 9788 15 path9788d15=true := by decide +kernel
theorem proof9788d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 9788 (2^15) :=
  NativeUpperPathAPI.sound inv fund test9788d15
private def path26172d16 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [1018,590,448])
(.done [832,1485,448]))
(.done [916,623,1196,67,448]))
(.done [916,623,1196,448]))
(.fork (.done [402,246,461,563])
(.fork (.done [402,1033,196,1161])
(.fork (.done [402,1233,633])
(.fork (.done [832,630,1161])
(.done [402,1033,1080,1161]))))))
(.done [402,1033,267,633]))
(.done [402,479,1376]))
private theorem test26172d16 : verify pool buyer (upper buyer) 26172 16 path26172d16=true := by decide +kernel
theorem proof26172d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 26172 (2^16) :=
  NativeUpperPathAPI.sound inv fund test26172d16
private def path58940d18 : Tree := (.fork (.done [832,479,1376])
(.fork (.fork (.done [832,1285,221,563])
(.done [832,428,858,1089]))
(.fork (.done [832,1136,633])
(.fork (.done [832,479,858,1089])
(.done [832,1033,1043,1086,448])))))
private theorem test58940d18 : verify pool buyer (upper buyer) 58940 18 path58940d18=true := by decide +kernel
theorem proof58940d18 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 58940 (2^18) :=
  NativeUpperPathAPI.sound inv fund test58940d18
private def path190012d18 : Tree := (.fork (.done [1271,203,1136,633])
(.fork (.fork (.fork (.fork (.done [832,870,1376])
(.fork (.done [1018,963,221,563])
(.fork (.fork (.done [1018,590,448])
(.done [1018,448]))
(.done [1271,866,1196,448]))))
(.fork (.done [1271,454,996,1322,633])
(.done [1246,1119,221,563])))
(.done [1271,866,1196,67,1322,1325]))
(.fork (.done [832,870,1376])
(.fork (.fork (.done [812,1033,448])
(.done [1018,378,448]))
(.done [812,500,1325])))))
private theorem test190012d18 : verify pool buyer (upper buyer) 190012 18 path190012d18=true := by decide +kernel
theorem proof190012d18 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 190012 (2^18) :=
  NativeUpperPathAPI.sound inv fund test190012d18
end CollatzConjecture.ProfileFirst21Forest

namespace CollatzConjecture.ProfileFirst21Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open ProfileFirst21Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path124476d17 : Tree := (.fork (.done [832,870,1376])
(.fork (.done [1271,866,858,1089])
(.fork (.fork (.done [832,1062,753,155,1161])
(.fork (.fork (.done [832,246,461,563])
(.done [832,1136,633]))
(.done [832,1136,856,1086,448])))
(.fork (.fork (.done [832,1033,633])
(.done [832,1033,996,1326,378,448]))
(.fork (.done [832,1033,753,155,1161])
(.fork (.done [832,500,633])
(.done [832,1033,448])))))))
private theorem test124476d17 : verify pool buyer (upper buyer) 124476 17 path124476d17=true := by decide +kernel
theorem proof124476d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 124476 (2^17) :=
  NativeUpperPathAPI.sound inv fund test124476d17
private def path5692d14 : Tree := (.done [1299,479,1376])
private theorem test5692d14 : verify pool buyer (upper buyer) 5692 14 path5692d14=true := by decide +kernel
theorem proof5692d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5692 (2^14) :=
  NativeUpperPathAPI.sound inv fund test5692d14
private def path13884d15 : Tree := (.fork (.fork (.done [916,623,1196,67,997,1065,448])
(.done [916,623,1196,67,1322,358,1065,448]))
(.done [1271,203,1233,932,448]))
private theorem test13884d15 : verify pool buyer (upper buyer) 13884 15 path13884d15=true := by decide +kernel
theorem proof13884d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 13884 (2^15) :=
  NativeUpperPathAPI.sound inv fund test13884d15
private def path30268d16 : Tree := (.done [1271,1136,633])
private theorem test30268d16 : verify pool buyer (upper buyer) 30268 16 path30268d16=true := by decide +kernel
theorem proof30268d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 30268 (2^16) :=
  NativeUpperPathAPI.sound inv fund test30268d16
private def path63036d17 : Tree := (.done [1271,1033,994,448])
private theorem test63036d17 : verify pool buyer (upper buyer) 63036 17 path63036d17=true := by decide +kernel
theorem proof63036d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 63036 (2^17) :=
  NativeUpperPathAPI.sound inv fund test63036d17
private def path128572d19 : Tree := (.fork (.fork (.fork (.done [832,696,1376])
(.fork (.fork (.done [1271,690,1326,4,448])
(.done [766,1236,448]))
(.done [1271,1316,121,235,379,448])))
(.fork (.fork (.fork (.fork (.done [916,999,121,235,379,448])
(.fork (.done [832,696,362,1089])
(.fork (.fork (.done [832,696,551,633])
(.done [832,122,1376]))
(.done [916,999,1326,4,448]))))
(.fork (.done [916,999,121,757,1089])
(.done [1362,1376])))
(.done [766,258,1322,358,1065,448]))
(.fork (.done [832,696,1376])
(.done [1271,1136,7,235,379,448]))))
(.done [1271,1316,360,514]))
private theorem test128572d19 : verify pool buyer (upper buyer) 128572 19 path128572d19=true := by decide +kernel
theorem proof128572d19 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 128572 (2^19) :=
  NativeUpperPathAPI.sound inv fund test128572d19
private def path390716d19 : Tree := (.fork (.done [1299,999,997,358,1065,448])
(.done [832,696,1376]))
private theorem test390716d19 : verify pool buyer (upper buyer) 390716 19 path390716d19=true := by decide +kernel
theorem proof390716d19 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 390716 (2^19) :=
  NativeUpperPathAPI.sound inv fund test390716d19
private def path259644d18 : Tree := (.fork (.done [1271,1285,221,1065,448])
(.done [1271,1136,1086,448]))
private theorem test259644d18 : verify pool buyer (upper buyer) 259644 18 path259644d18=true := by decide +kernel
theorem proof259644d18 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 259644 (2^18) :=
  NativeUpperPathAPI.sound inv fund test259644d18
private def path3644d12 : Tree := (.done [1018,963,1118,551,563])
private theorem test3644d12 : verify pool buyer (upper buyer) 3644 12 path3644d12=true := by decide +kernel
theorem proof3644d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3644 (2^12) :=
  NativeUpperPathAPI.sound inv fund test3644d12
private def path316d10 : Tree := (.done [832,1378,203,479,1376])
private theorem test316d10 : verify pool buyer (upper buyer) 316 10 path316d10=true := by decide +kernel
theorem proof316d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 316 (2^10) :=
  NativeUpperPathAPI.sound inv fund test316d10
private def path828d14 : Tree := (.fork (.fork (.done [1271,623,1196])
(.done [1271,1342,246,207,131,448]))
(.fork (.fork (.fork (.fork (.fork (.fork (.done [1271,685,855,754,448])
(.fork (.done [1437,1414,82,1236,863])
(.done [1246,1316,448])))
(.done [1271,623,1164]))
(.done [832,845,630,293,356,931,448]))
(.done [1271,690,571,1289,448]))
(.done [1271,623,1196]))
(.fork (.fork (.done [1271,623,1196])
(.fork (.done [1271,1345,1033,234,448])
(.done [1271,690,1119,1316,220,448])))
(.done [845,1233,992,1289,448]))))
private theorem test828d14 : verify pool buyer (upper buyer) 828 14 path828d14=true := by decide +kernel
theorem proof828d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 828 (2^14) :=
  NativeUpperPathAPI.sound inv fund test828d14
private def path9020d14 : Tree := (.fork (.fork (.fork (.done [956,1471,962])
(.done [1271,1118,1414]))
(.fork (.done [832,326,630,1161])
(.fork (.done [1271,623,794])
(.done [832,326,1033]))))
(.done [816,508,556,571,1289,448]))
private theorem test9020d14 : verify pool buyer (upper buyer) 9020 14 path9020d14=true := by decide +kernel
theorem proof9020d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 9020 (2^14) :=
  NativeUpperPathAPI.sound inv fund test9020d14
private def path4924d15 : Tree := (.fork (.fork (.fork (.done [1271,1416,1267,571,931])
(.done [1271,999,575]))
(.done [1271,623,1331,1413]))
(.fork (.fork (.done [1271,1033,378,1413])
(.fork (.done [1271,690,551,563])
(.fork (.done [1271,1416])
(.done [1271,1316,356,931]))))
(.fork (.fork (.done [1271,1118,1413])
(.fork (.fork (.fork (.fork (.done [1271,1148])
(.done [1271,1118]))
(.done [1271,1304,997,135]))
(.done [1271,1416,1549]))
(.done [1271,1233,995,1195,1289])))
(.done [1271,1118,551,563]))))
private theorem test4924d15 : verify pool buyer (upper buyer) 4924 15 path4924d15=true := by decide +kernel
theorem proof4924d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4924 (2^15) :=
  NativeUpperPathAPI.sound inv fund test4924d15
private def path21308d15 : Tree := (.fork (.fork (.fork (.done [845,1033,629,1161])
(.fork (.fork (.done [845,1233,992,1161])
(.done [402,1233,992,1289,448]))
(.done [845,1033,448])))
(.fork (.fork (.done [1271,1481])
(.done [1271,1118,1413]))
(.done [1271,1033,448])))
(.fork (.done [845,1033,448])
(.done [845,1316,1161])))
private theorem test21308d15 : verify pool buyer (upper buyer) 21308 15 path21308d15=true := by decide +kernel
theorem proof21308d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 21308 (2^15) :=
  NativeUpperPathAPI.sound inv fund test21308d15
private def path13116d15 : Tree := (.fork (.done [1018,486,1033,207,109,448])
(.fork (.fork (.done [1271,999,575,571,1289,448])
(.fork (.done [1271,999,575,979])
(.done [1018,61,130,109,448])))
(.fork (.done [1271,1416,379,448])
(.fork (.fork (.done [1348,1285,571,1289,448])
(.done [1348,1136,633]))
(.fork (.done [1271,690,1376])
(.fork (.done [1348,1033,63,1161])
(.fork (.done [1348,1285,571,1289,448])
(.done [832,1485]))))))))
private theorem test13116d15 : verify pool buyer (upper buyer) 13116 15 path13116d15=true := by decide +kernel
theorem proof13116d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 13116 (2^15) :=
  NativeUpperPathAPI.sound inv fund test13116d15
private def path29500d16 : Tree := (.fork (.fork (.done [1271,1410,75,931,448])
(.fork (.fork (.done [1271,1233,207,109,448])
(.fork (.fork (.fork (.done [1271,1372,1090])
(.done [1271,630,1161]))
(.done [1271,689,74,356,931,448]))
(.done [1271,852,458,220,448])))
(.done [1121,1414,1516,414,448])))
(.fork (.done [1271,432,356,931,448])
(.fork (.done [1271,1463,448])
(.fork (.done [1271,1148,448])
(.done [1271,623,1196,448])))))
private theorem test29500d16 : verify pool buyer (upper buyer) 29500 16 path29500d16=true := by decide +kernel
theorem proof29500d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 29500 (2^16) :=
  NativeUpperPathAPI.sound inv fund test29500d16
end CollatzConjecture.ProfileFirst21Forest
