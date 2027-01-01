import Collatz.Community.Ledger.NativeLowerClockBookForms
namespace CollatzConjecture.NativeLowerClockBookForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeLowerClockBookForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d6 : Tree := (.fork (.fork (.done [129,1134,1321,882,1518,242,1707])
(.done [1773,1321]))
(.fork (.fork (.fork (.fork (.done [1576,1775])
(.done [1576,1775,172]))
(.done [1576,1775,517,1777,883,172]))
(.fork (.done [1576,1775,172])
(.done [497,406])))
(.fork (.done [497,406,882,956,1371])
(.done [1773,1621,1321]))))
private theorem test0d6 : verify pool buyer (upper buyer) 0 6 path0d6=true := by decide +kernel
theorem proof0d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^6) :=
  NativeUpperPathAPI.sound inv fund test0d6
private def path32d6 : Tree := (.fork (.fork (.fork (.fork (.done [173,882,1518,242,1707])
(.done [129,1438]))
(.done [129,1440,1438]))
(.fork (.fork (.done [1233,1483,1013,956,1371])
(.fork (.done [129,906,1134,1321])
(.done [1438])))
(.fork (.fork (.done [1771,122,1134,1321])
(.fork (.done [129,1134,1321])
(.done [863,1158,34,120,1545,1373,1163,1549,1573,276])))
(.done [1438]))))
(.done [1576,1775,882,1518,242,1707]))
private theorem test32d6 : verify pool buyer (upper buyer) 32 6 path32d6=true := by decide +kernel
theorem proof32d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 32 (2^6) :=
  NativeUpperPathAPI.sound inv fund test32d6
private def path16d5 : Tree := (.fork (.fork (.fork (.fork (.done [210,1480,151,1321])
(.done [1445,456,794,914,1093]))
(.fork (.done [210,1773,1621,1321])
(.fork (.done [261,1167,1576,1775])
(.done [261,551,1775]))))
(.done [497,406]))
(.fork (.done [129,686,1773,1621,1321,882])
(.fork (.fork (.done [129,686,210,1621,1321,882,764,1429])
(.fork (.done [1439,1606,1022,635,764,1429])
(.done [129,686,1325,267])))
(.fork (.fork (.done [1439,1291,1161,764,1429])
(.done [1490,1482,1117,133,764,1429]))
(.done [1439,1606,1022,635,764,1429])))))
private theorem test16d5 : verify pool buyer (upper buyer) 16 5 path16d5=true := by decide +kernel
theorem proof16d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 16 (2^5) :=
  NativeUpperPathAPI.sound inv fund test16d5
private def path8d6 : Tree := (.fork (.done [1621,1321,933,1323,883,238,1333])
(.fork (.fork (.done [1775,173,1483,1380,762,401])
(.fork (.done [414,1134,216,1372,1438])
(.done [309,1598,1313])))
(.fork (.done [1323,1483,526,130,701,194,239,1642,1307])
(.done [1323,1483,1450,1301,1426,1117,133,1518,242,1707]))))
private theorem test8d6 : verify pool buyer (upper buyer) 8 6 path8d6=true := by decide +kernel
theorem proof8d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 8 (2^6) :=
  NativeUpperPathAPI.sound inv fund test8d6
private def path40d6 : Tree := (.fork (.fork (.fork (.fork (.done [1577,1166,1323,1483,1308,903])
(.done [1381,1518,1313]))
(.fork (.fork (.fork (.done [1490])
(.done [523]))
(.done [173,1483]))
(.fork (.done [129,1770,932,1490,522,194,1313])
(.done [1577,1166,1323,1483,522,194,1313]))))
(.fork (.fork (.fork (.done [696,357,1233,883])
(.done [1439,898,148,1560,1517,1389,1313]))
(.done [1439,947,1704,1313]))
(.done [1614,1733,1291,864,1161,1482,883])))
(.fork (.done [932,173,882,1483,1350,462,1639,1175,1043,1593,1518,242,1707])
(.done [932,173,882,1483,1491])))
private theorem test40d6 : verify pool buyer (upper buyer) 40 6 path40d6=true := by decide +kernel
theorem proof40d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 40 (2^6) :=
  NativeUpperPathAPI.sound inv fund test40d6
private def path24d7 : Tree := (.fork (.fork (.fork (.done [1258,15,1548,1372,1290,1027])
(.fork (.fork (.fork (.done [1666,1137,1297])
(.done [1666,530,1573,929,1027]))
(.done [414,906,733,383,112,829]))
(.fork (.done [1620,1772])
(.done [414,906,1031,1165,1198,1003]))))
(.done [1614,1733,1027]))
(.done [129,1134,1480,1614,1733,1027]))
private theorem test24d7 : verify pool buyer (upper buyer) 24 7 path24d7=true := by decide +kernel
theorem proof24d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 24 (2^7) :=
  NativeUpperPathAPI.sound inv fund test24d7
private def path88d7 : Tree := (.fork (.fork (.fork (.fork (.done [1323,172,1774])
(.done [129,1134,216,1028,1372,1560,1707]))
(.done [1621,1321,173,1642,917]))
(.fork (.done [100,1773,1621,1321,933])
(.fork (.fork (.done [129,1134,216,1028,1372,95,931,1027])
(.done [129,1134,216,1028,1372,95,931,785,1290,1732,1615]))
(.done [1621,1321,933]))))
(.fork (.done [1621,1321,1774])
(.fork (.fork (.done [1439,785,1598,1313])
(.done [1439,785,1179,206,1435,1508,1644,308]))
(.done [1439,785,1473,1598,1313]))))
private theorem test88d7 : verify pool buyer (upper buyer) 88 7 path88d7=true := by decide +kernel
theorem proof88d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 88 (2^7) :=
  NativeUpperPathAPI.sound inv fund test88d7
private def path56d7 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [761])
(.done [776,548,1732,1615]))
(.done [129,828,1200,1003]))
(.fork (.done [761])
(.fork (.fork (.done [129,828,1200,1003])
(.done [260]))
(.fork (.done [1576,1775,1324])
(.fork (.done [137,1198,1003])
(.done [137,1198,603,601,1003]))))))
(.fork (.done [761])
(.done [776,1345,1198,1003])))
(.fork (.fork (.fork (.done [1290,1027])
(.done [1775,1324]))
(.done [1576,1775,1324]))
(.done [129,1134,1480,1198,1003])))
private theorem test56d7 : verify pool buyer (upper buyer) 56 7 path56d7=true := by decide +kernel
theorem proof56d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 56 (2^7) :=
  NativeUpperPathAPI.sound inv fund test56d7
private def path120d7 : Tree := (.fork (.done [101,1621,1321,933,1323,1483,1518,242,1707])
(.fork (.fork (.done [1614,1733,1027])
(.fork (.done [1504,1597,1308,998])
(.done [762,320])))
(.done [551,1775,882,1483,1518,242,1707])))
private theorem test120d7 : verify pool buyer (upper buyer) 120 7 path120d7=true := by decide +kernel
theorem proof120d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 120 (2^7) :=
  NativeUpperPathAPI.sound inv fund test120d7
private def path4d6 : Tree := (.fork (.fork (.fork (.done [1775,270,1496,737,1117,133,1614])
(.fork (.done [1775,634,1607])
(.done [1445,1614])))
(.fork (.done [1775,1518,242,1707])
(.fork (.done [1775,1587,1749,692,715,1302,133,1614])
(.fork (.done [1775,933,760,947,1363,1707])
(.done [1775,1614])))))
(.done [1775,710,1674,1673,1518,242,1707]))
private theorem test4d6 : verify pool buyer (upper buyer) 4 6 path4d6=true := by decide +kernel
theorem proof4d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4 (2^6) :=
  NativeUpperPathAPI.sound inv fund test4d6
private def path36d7 : Tree := (.fork (.fork (.fork (.done [1372])
(.done [1445,463,1685,483,1304,891,1502,810,1372]))
(.done [1325,933,1372]))
(.fork (.fork (.done [1037,947,478,242,1707])
(.fork (.done [1094,1037,1483,1305,482,1518,242,1561])
(.fork (.done [1771,122,1075])
(.done [133,1439,752,1569]))))
(.done [1325,710,1674,1673,1483,1352,1748,1327,1518,242,1707])))
private theorem test36d7 : verify pool buyer (upper buyer) 36 7 path36d7=true := by decide +kernel
theorem proof36d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 36 (2^7) :=
  NativeUpperPathAPI.sound inv fund test36d7
end CollatzConjecture.NativeLowerClockBookForest

namespace CollatzConjecture.NativeLowerClockBookForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeLowerClockBookForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path100d7 : Tree := (.fork (.fork (.done [884,1037,1483,1274,1444,374,789,1518,242,1707])
(.done [1324,789,1518,242,1707]))
(.fork (.fork (.fork (.done [277,759,1421])
(.fork (.fork (.done [129,1133,731,438,869,1481,761])
(.done [805,1261,1481,761]))
(.done [129,354,62,1265,1003,1481,761])))
(.fork (.done [129,1133,1441,1345,681,495,151])
(.done [129,1133,731,438,869])))
(.fork (.done [980,280,894,889,1428,765,277,759,109])
(.done [634,1598,1313]))))
private theorem test100d7 : verify pool buyer (upper buyer) 100 7 path100d7=true := by decide +kernel
theorem proof100d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 100 (2^7) :=
  NativeUpperPathAPI.sound inv fund test100d7
private def path20d7 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [806,1777,634,1411,1660])
(.done [1771,1003]))
(.done [1775,1267,1085,1269,885,918,1707]))
(.fork (.fork (.done [129,1003,1133,1372,109,1575,1549,1550,1375])
(.done [1775,1267,221,882,634,1598,1313]))
(.fork (.done [1775,1623,934,735,882,634,1598,1313])
(.done [1775,1623,1624,634,1598,1313]))))
(.fork (.done [1004,688,1491,1085,1269,885,1518,242,1707])
(.done [1775,712,1624,1036,885,1518,242,1707])))
(.fork (.fork (.done [1775,1673,1518,242,1707])
(.done [1775,1673,1483,1361,339,308,1705,946,918,238,1333,634,1598,1313]))
(.done [1775,1673,431,1169,1494,1010,975,937,1086,1518,242,1707])))
private theorem test20d7 : verify pool buyer (upper buyer) 20 7 path20d7=true := by decide +kernel
theorem proof20d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 20 (2^7) :=
  NativeUpperPathAPI.sound inv fund test20d7
private def path84d7 : Tree := (.fork (.fork (.fork (.done [932,711,1614,291,599])
(.done [932,1774,1577,1670]))
(.done [932,711,837,1348,1634,1518,242,1561]))
(.fork (.fork (.done [882,431,1169,1010,947,1363,1561])
(.fork (.done [932,1624,431,1169,1494,1010,947,1363,1561])
(.done [1614,291,599])))
(.fork (.fork (.done [932,1774])
(.done [932,1673,1483,1361,308,1698,540]))
(.fork (.done [882,133,1208,1210,1088,1518,242,1561])
(.done [932,1673,1322,761])))))
private theorem test84d7 : verify pool buyer (upper buyer) 84 7 path84d7=true := by decide +kernel
theorem proof84d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 84 (2^7) :=
  NativeUpperPathAPI.sound inv fund test84d7
private def path52d6 : Tree := (.fork (.done [932,1673,1518,242,1707])
(.fork (.fork (.done [932])
(.done [932,882,1483,267,1428,765,1518,242,1561]))
(.fork (.fork (.done [1775,882,1008,1676,475,1555,1490,1450,1518,242,1707])
(.done [1775]))
(.done [1775,1324]))))
private theorem test52d6 : verify pool buyer (upper buyer) 52 6 path52d6=true := by decide +kernel
theorem proof52d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 52 (2^6) :=
  NativeUpperPathAPI.sound inv fund test52d6
private def path12d4 : Tree := (.fork (.fork (.fork (.fork (.done [129,686,922,1517,946,1337,1607])
(.done [1577,1670,253,332,387,56,831,1445,1450,634,1607]))
(.done []))
(.fork (.fork (.done [])
(.fork (.fork (.done [414,686,922,1607])
(.done [414,686,922,1152,1705,946,1337,1607]))
(.done [414,686,922,1022,1607])))
(.fork (.done [414,686,932,1445,213,462,634,1607])
(.done [1577,1670,551]))))
(.fork (.fork (.fork (.done [414,686,1480,1666,776])
(.done [882,1518,242,1707]))
(.fork (.done [129,686])
(.done [129,686,497,406,1445,1450,132,1483,1332,556,892,239,694,973,1507,1597,1518,1707])))
(.fork (.done [882,634,1607])
(.fork (.done [414,686,932,1445,1450,634,1607])
(.done [634,1607])))))
private theorem test12d4 : verify pool buyer (upper buyer) 12 4 path12d4=true := by decide +kernel
theorem proof12d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12 (2^4) :=
  NativeUpperPathAPI.sound inv fund test12d4
private def path2d8 : Tree := (.fork (.fork (.done [687,128,1481,1773,1621,1321,1518,242,1707])
(.done [21,1381,1518,242,1707]))
(.fork (.fork (.done [1439,785,1122,1432,1518,242,1707])
(.fork (.done [1667,604,1481,922,61,1607])
(.done [1663])))
(.fork (.done [1667,604,1481,922,61,1607])
(.done [1614,1472]))))
private theorem test2d8 : verify pool buyer (upper buyer) 2 8 path2d8=true := by decide +kernel
theorem proof2d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2 (2^8) :=
  NativeUpperPathAPI.sound inv fund test2d8
private def path130d8 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [687,128,681,1323,1232,311,1439])
(.fork (.done [261,39,1553,1439])
(.done [687])))
(.fork (.fork (.done [687,906,1422,968,427,787,1132,1439])
(.done [687,906,1422,217,1323,1036,1439]))
(.done [687,906,932,634,1607])))
(.fork (.done [1577,1323,1483,634,1607])
(.done [687,128,681,1323,1483,634,1607])))
(.fork (.done [687,906,183,1417,1613,437,1197,1438,1769,1064])
(.done [687,128,681,1323,1483,634,1607])))
(.fork (.fork (.done [642,1079,20,173,882,1483,634,1607])
(.done [687,1134,1323,1483,634,1607]))
(.fork (.done [1005,1381,634,1607])
(.fork (.done [1472])
(.done [21,1381,634,1607])))))
private theorem test130d8 : verify pool buyer (upper buyer) 130 8 path130d8=true := by decide +kernel
theorem proof130d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 130 (2^8) :=
  NativeUpperPathAPI.sound inv fund test130d8
private def path66d7 : Tree := (.done [1032,764,1429,266,685,979,1518,242,1707])
private theorem test66d7 : verify pool buyer (upper buyer) 66 7 path66d7=true := by decide +kernel
theorem proof66d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 66 (2^7) :=
  NativeUpperPathAPI.sound inv fund test66d7
private def path34d6 : Tree := (.fork (.fork (.fork (.fork (.done [922,1699,1313])
(.done [762,320,1483,634,1607]))
(.done [210,582,1621,1321,1483,634,1607]))
(.fork (.done [210,1621,1321,1483,634,1607])
(.done [1004,697,173,882,1483,634,1607])))
(.fork (.fork (.fork (.done [687,128,558,480,1061])
(.done [1372,1737]))
(.fork (.done [1095,882,1483,1518,242,1707])
(.done [687,128,1323,1483,1518,242,1707])))
(.done [1439])))
private theorem test34d6 : verify pool buyer (upper buyer) 34 6 path34d6=true := by decide +kernel
theorem proof34d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 34 (2^6) :=
  NativeUpperPathAPI.sound inv fund test34d6
private def path18d6 : Tree := (.fork (.fork (.done [1381,1518,242,1707])
(.fork (.done [687,128,194,1439,785])
(.fork (.done [129,1134,1775,1439,785])
(.fork (.done [354,1265,1134])
(.done [354,1265,1134,1032,1483,1518,242,1707])))))
(.fork (.fork (.done [687,906,733,1741,1134,1773,1621,1321,1094,1554,1624,1483,1518,242,1707])
(.done [687,906,1134,1773,1621,1321,1439,785]))
(.fork (.fork (.fork (.done [687,906,1134,1773,1621,1321,1483,634,1717])
(.done [1219,1095,1483,349,1642,917]))
(.fork (.done [687,1773,1621,1321,1483,1518,242,1707])
(.done [1095,1483,1518,242,1707])))
(.fork (.done [687,906,1134,1773,1621,1321,1483,1510,1358,308])
(.done [687,128,1202,1741,1134,1773,1621,1321,1483,1518,242,1707])))))
private theorem test18d6 : verify pool buyer (upper buyer) 18 6 path18d6=true := by decide +kernel
theorem proof18d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 18 (2^6) :=
  NativeUpperPathAPI.sound inv fund test18d6
private def path50d6 : Tree := (.fork (.fork (.fork (.done [])
(.done [1624,1483,1518,242,1707]))
(.fork (.done [21,1004,1445,1450,1483,1518,242,1707])
(.fork (.done [21,1004])
(.done [21,1004,789,882,1483,1518,242,1707]))))
(.done [1439,785]))
private theorem test50d6 : verify pool buyer (upper buyer) 50 6 path50d6=true := by decide +kernel
theorem proof50d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 50 (2^6) :=
  NativeUpperPathAPI.sound inv fund test50d6
end CollatzConjecture.NativeLowerClockBookForest

namespace CollatzConjecture.NativeLowerClockBookForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeLowerClockBookForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path10d6 : Tree := (.fork (.fork (.fork (.done [1483,1491,764,1429,1518,242,1707])
(.done [195,1333,1642,411,1432,1491,1160,531,1474,1472]))
(.done [837,1348,431,1169,1494,1631,1491,764,1429,1518,242,1707]))
(.fork (.fork (.done [1490,134,1147,1518,242,1707])
(.fork (.done [1490,842,613,1355,634,545,1607])
(.done [1082,563,608,1681,1140,626,1119,1498,1091,1275,349,634,545,1607])))
(.done [687,906,558,480,1571])))
private theorem test10d6 : verify pool buyer (upper buyer) 10 6 path10d6=true := by decide +kernel
theorem proof10d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 10 (2^6) :=
  NativeUpperPathAPI.sound inv fund test10d6
private def path42d6 : Tree := (.fork (.fork (.done [532,903])
(.fork (.fork (.done [687])
(.done [1451,1491,532,903]))
(.done [1324,362,1032,532,903])))
(.fork (.fork (.done [1642,917])
(.done [764,1429,464,403,196,1685,1350,462,1518,242,1707]))
(.fork (.fork (.done [1490,690,1239])
(.fork (.done [1682,1140,626,348,1044,1483,1433,798])
(.done [183,318,1541,1613,91,1768,1372,1292,931,965,1547])))
(.fork (.fork (.done [1774,1439])
(.done [1642,1333]))
(.done [407,496,1775,1490,978,1518,242,1707])))))
private theorem test42d6 : verify pool buyer (upper buyer) 42 6 path42d6=true := by decide +kernel
theorem proof42d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 42 (2^6) :=
  NativeUpperPathAPI.sound inv fund test42d6
private def path26d6 : Tree := (.fork (.fork (.fork (.done [1484,688,522,1333])
(.done [1484,688,1274,1784,1276,1118,979,285,840,1350,462,1352,634,1607]))
(.fork (.fork (.done [882,1301,1426,629,1209,1749,1518,242,1707])
(.fork (.done [882,1483,1361,338,702,845,946,1707])
(.done [882,1483,1361,338,702,845,946,1603,242,1707])))
(.fork (.fork (.done [1094,882,1301,1426,629,1209,1749,634,1607])
(.fork (.done [523,1361,338,1645,1509,1434,184,904,540])
(.done [523,1361,338,1359,308,1699,1313])))
(.done [1681,1683,270,764,1429,1333]))))
(.fork (.fork (.done [687,128,1345,1164,1030,1134,1480,1666,1474,1472])
(.done [882,1361,845,1707]))
(.fork (.done [1682,1140,626,1352,1787,1690,698,397,231,1518,242,1707])
(.done [687,128,1345,1164,1030,1134,922,1522,1700,1703,904,540]))))
private theorem test26d6 : verify pool buyer (upper buyer) 26 6 path26d6=true := by decide +kernel
theorem proof26d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 26 (2^6) :=
  NativeUpperPathAPI.sound inv fund test26d6
private def path58d6 : Tree := (.fork (.fork (.done [687,128,1345,1164,1030,1134,1378,1775,764,1429,456,617,1225,266,685,634,1607])
(.done [687,128,1345,1164,1030,1134,1378,1775,710,1675,1673,1483,1352,1120,349,634,1607]))
(.fork (.done [789,933,1323,1483,1780,134,1147,1518,242,1707])
(.fork (.fork (.done [922,545,1522,1707])
(.fork (.done [922,545,1606,635,1518,242,1707])
(.done [1114,1219,1490,236,405,1518,242,1707])))
(.fork (.done [173,882,1483,1780,978,1518,242,1707])
(.done [687,128,1345,1164,1030,1134,1663,203])))))
private theorem test58d6 : verify pool buyer (upper buyer) 58 6 path58d6=true := by decide +kernel
theorem proof58d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 58 (2^6) :=
  NativeUpperPathAPI.sound inv fund test58d6
private def path6d5 : Tree := (.fork (.fork (.done [764,1429,196,1685,634,1607])
(.fork (.done [640,1162,1439,785,1343,1572])
(.done [764,1429,1352,630,1039,1588,1483,634,1607])))
(.fork (.fork (.fork (.fork (.fork (.done [918,702,845,1698,1702,55,540])
(.done [1332,968,217,687,906]))
(.done [634,1607]))
(.done [1450,1483,634,1607]))
(.done [1483,634,1607]))
(.fork (.fork (.done [1483,634,1607])
(.done [261,66,551,1775,1033]))
(.done [1332]))))
private theorem test6d5 : verify pool buyer (upper buyer) 6 5 path6d5=true := by decide +kernel
theorem proof6d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6 (2^5) :=
  NativeUpperPathAPI.sound inv fund test6d5
private def path22d7 : Tree := (.fork (.fork (.done [414,686,1378,1775,764,1429,1353,196,462,716,1223,1482,367,1624,634,1607])
(.done [764,1429,1353,196,462,716,1223,1482,367,1624,634,1607]))
(.fork (.fork (.fork (.fork (.fork (.done [1186,650,615,1336,340,1607])
(.fork (.done [1186,99,1607])
(.done [1186,99,1153,1530,1532])))
(.fork (.done [414,686,922,340,1607])
(.done [805,302,1472])))
(.fork (.done [414,686,922,340,1607])
(.done [805,302,1663])))
(.fork (.done [1774,1379,922,340,1607])
(.done [414,686,922,340,1607])))
(.fork (.done [414,686,922,1337,544,51,725,1023,1607])
(.done [933,1076,1323,367,1624,634,1607]))))
private theorem test22d7 : verify pool buyer (upper buyer) 22 7 path22d7=true := by decide +kernel
theorem proof22d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 22 (2^7) :=
  NativeUpperPathAPI.sound inv fund test22d7
private def path86d7 : Tree := (.fork (.done [1488,778,882,634,1607])
(.fork (.fork (.done [129,1075])
(.done [414,686,922,1337,1242,1463]))
(.done [1490,1350,197,634,1607])))
private theorem test86d7 : verify pool buyer (upper buyer) 86 7 path86d7=true := by decide +kernel
theorem proof86d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 86 (2^7) :=
  NativeUpperPathAPI.sound inv fund test86d7
private def path54d6 : Tree := (.fork (.fork (.fork (.fork (.done [1033,363,1325,922,545,1724,1472])
(.done [1320,1620,1772,922,341,1564,1652,1607]))
(.fork (.done [922,1152,1388,1516,1707])
(.fork (.done [553,609,712,1624,634,1607])
(.done [553,609,882,634,1607]))))
(.fork (.fork (.done [764,1429,1353,634,1607])
(.done [764,1429,1119,463,197,634,1607]))
(.done [1320,1620,1772,922,545,1336,1194,821,1256,227,1472])))
(.done [261,66,551,1775,1488,778,882,634,1607]))
private theorem test54d6 : verify pool buyer (upper buyer) 54 6 path54d6=true := by decide +kernel
theorem proof54d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 54 (2^6) :=
  NativeUpperPathAPI.sound inv fund test54d6
private def path14d5 : Tree := (.fork (.fork (.fork (.fork (.done [1428,765,1219,1490,1450,1518,242,1707])
(.done [1518,242,1707]))
(.fork (.fork (.fork (.fork (.done [1518,242,1707])
(.done [1428,765,1774,687,415]))
(.fork (.done [805,1261,63,355,128])
(.fork (.done [1451,1433,798])
(.done [195,700,1562,1707]))))
(.fork (.done [270,1483,1518,242,1563])
(.done [1518,242,1563])))
(.fork (.done [1428,765,1486,1673,1518,242,1707])
(.done [1518,242,1707]))))
(.fork (.done [1518,242,1707])
(.done [1428,765,1774,687,415])))
(.fork (.done [1518,242,1707])
(.fork (.done [1099,527,1518,242,1707])
(.done [1428,765,1095,609,1580,1490,1450,1518,242,1707]))))
private theorem test14d5 : verify pool buyer (upper buyer) 14 5 path14d5=true := by decide +kernel
theorem proof14d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 14 (2^5) :=
  NativeUpperPathAPI.sound inv fund test14d5
private def path30d5 : Tree := (.fork (.fork (.fork (.done [1774,550,67,260,922,1562,1707])
(.fork (.done [1208,1483,1518,242,1707])
(.done [764,1429,1240,369,410,917])))
(.fork (.done [933])
(.done [1011,1631,1518,242,1707])))
(.fork (.fork (.done [1774,550,67,260,1445,1450,1518,242,1707])
(.done [1383,1140,626,1146,718,1350,462,1518,242,1707]))
(.fork (.fork (.done [764,1429,1146,718,1013,1450,1642,315,1333])
(.done [764,1429,1146,718,1013,1041,1642,315,1333]))
(.done []))))
private theorem test30d5 : verify pool buyer (upper buyer) 30 5 path30d5=true := by decide +kernel
theorem proof30d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 30 (2^5) :=
  NativeUpperPathAPI.sound inv fund test30d5
end CollatzConjecture.NativeLowerClockBookForest

namespace CollatzConjecture.NativeLowerClockBookForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeLowerClockBookForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path1d7 : Tree := (.fork (.fork (.fork (.fork (.done [634,1607,541,1698,720,919])
(.done [1350,462,1352,1450,541,1698,1280,919]))
(.done [781,1352,1491,541,1698,1280,919]))
(.done [1332,239,459,883,541,1698,1280,919]))
(.done [1332,239,541,1698,1280,919]))
private theorem test1d7 : verify pool buyer (upper buyer) 1 7 path1d7=true := by decide +kernel
theorem proof1d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1 (2^7) :=
  NativeUpperPathAPI.sound inv fund test1d7
private def path65d8 : Tree := (.fork (.fork (.fork (.fork (.done [1332,239,932,640,1738,707,1027])
(.done [1332,411,1386]))
(.done [956,1476,1128,296,163,257,69,1532]))
(.fork (.done [1332,239,541,1699,1701,1562,1523])
(.done [1332,239,932,640,1738,707,1574,1027])))
(.done [1273,1783,1173,1017,1014,1274,1444,932,640,1738,707,1574,1027,784]))
private theorem test65d8 : verify pool buyer (upper buyer) 65 8 path65d8=true := by decide +kernel
theorem proof65d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 65 (2^8) :=
  NativeUpperPathAPI.sound inv fund test65d8
private def path193d8 : Tree := (.fork (.fork (.fork (.fork (.done [1332,1309,933,1473])
(.done [1332,239,784]))
(.fork (.fork (.done [1444,1473])
(.done [1332,239,784]))
(.fork (.done [1332,239,918,1281,1466,488,1523])
(.fork (.done [1332,239,784])
(.done [1097,457,1444,1473])))))
(.fork (.done [1332,239,1473])
(.done [1332,239,784])))
(.fork (.done [1332,239,800,1704,1601,1599,1129])
(.done [1332,239,784])))
private theorem test193d8 : verify pool buyer (upper buyer) 193 8 path193d8=true := by decide +kernel
theorem proof193d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 193 (2^8) :=
  NativeUpperPathAPI.sound inv fund test193d8
private def path33d8 : Tree := (.fork (.fork (.fork (.done [1332,239,1128,1532])
(.done [1332,239,214,86,1701,1532]))
(.fork (.done [922,1403,545,1023,1336,1653,1565,1536])
(.done [1332,239,907,686,1473,1109])))
(.fork (.fork (.fork (.fork (.done [1332,239,1046,1150])
(.done [902,1309,1026,1575]))
(.done [1332,239,1026,108,679]))
(.fork (.done [554,278,1026,1575])
(.done [170,1777,1706,69,1532])))
(.fork (.fork (.fork (.done [1332,239,1473,1724])
(.done [799,157,1725,43,1109]))
(.done [634,360,821,1231]))
(.fork (.fork (.done [554,278,1473,1724,1414,373,596,107,961])
(.done [554,278,687,622,1026]))
(.fork (.done [1483,1444,1324,1026,108])
(.done [554,278,1128,162,297,1213]))))))
private theorem test33d8 : verify pool buyer (upper buyer) 33 8 path33d8=true := by decide +kernel
theorem proof33d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 33 (2^8) :=
  NativeUpperPathAPI.sound inv fund test33d8
private def path161d8 : Tree := (.fork (.fork (.fork (.done [1428,765,1320,1620,686,897,1645,1509])
(.done [1332,239,1769,90]))
(.done [1332,239,1769,90,531,1344,1770,1706,1129]))
(.fork (.fork (.fork (.fork (.done [1332,239,1706,650,69,1532])
(.done [1483,1491,1681]))
(.done [172,1160,1071,1027]))
(.done [1306,239,216]))
(.done [170,1777,687,622,1769,90])))
private theorem test161d8 : verify pool buyer (upper buyer) 161 8 path161d8=true := by decide +kernel
theorem proof161d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 161 (2^8) :=
  NativeUpperPathAPI.sound inv fund test161d8
private def path97d10 : Tree := (.fork (.fork (.fork (.fork (.done [1332,239,1756,1709,1524])
(.fork (.done [1232,1005,1418,1735])
(.done [1332,239,640,1575,1549])))
(.done [172,909,1774,495,784]))
(.fork (.fork (.done [1322,784])
(.done [1483,1119,1473]))
(.done [956,1476,1371,1614,561,1288])))
(.fork (.fork (.done [897])
(.done [897,156,1103,530]))
(.done [1332,239,784])))
private theorem test97d10 : verify pool buyer (upper buyer) 97 10 path97d10=true := by decide +kernel
theorem proof97d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 97 (2^10) :=
  NativeUpperPathAPI.sound inv fund test97d10
private def path609d10 : Tree := (.fork (.fork (.done [1456,913,1473])
(.fork (.done [1332,239,1128,294,1532])
(.fork (.done [1436,1727,1571,672,751])
(.fork (.done [1706,1396,1709,1524])
(.fork (.done [1436,1727,448,451,856,1659])
(.done [1473,1377,1769]))))))
(.fork (.fork (.fork (.done [1332,239,490,755])
(.fork (.fork (.done [1473,1062,675])
(.done [956,209]))
(.done [1473,226,924])))
(.done [1518,1363,1707,1473]))
(.fork (.done [1706,243,1396,1709,1524])
(.fork (.done [1332,239,882,1251,1183,542,1651,7,1396,1709,1524])
(.fork (.done [1332,239,1128,294,1532])
(.fork (.done [799,1020,1473])
(.done [799,1020,1473,18,1532])))))))
private theorem test609d10 : verify pool buyer (upper buyer) 609 10 path609d10=true := by decide +kernel
theorem proof609d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 609 (2^10) :=
  NativeUpperPathAPI.sound inv fund test609d10
private def path353d9 : Tree := (.fork (.done [564,1095,1777,541,1696,919])
(.done [541,84,1310,919]))
private theorem test353d9 : verify pool buyer (upper buyer) 353 9 path353d9=true := by decide +kernel
theorem proof353d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 353 (2^9) :=
  NativeUpperPathAPI.sound inv fund test353d9
private def path225d9 : Tree := (.fork (.fork (.fork (.fork (.done [1332,239,1707,1473,1724,454,287,473,106,597,40])
(.done [1332,239,1337,454,287,473,821,1231]))
(.fork (.done [1332,239,243,1466,665,1523])
(.fork (.done [634,1607,541,1599,1467,1524])
(.done [1332,239,1128,162,1532]))))
(.done [1332,239,896,541,1698,84,919]))
(.fork (.fork (.fork (.done [1332,239,1694,337,919,729,1412,1763,83,106,450,1766,41,514,959])
(.fork (.done [1483,941,987,1599,1562,1523])
(.fork (.fork (.done [1483,1450,922,1405,1564,341])
(.done [1332,239,1337,589,53,1532]))
(.fork (.done [634,1562,1524])
(.done [956,226,924])))))
(.done [1332,239,243,1517,359,1599,1282,1524]))
(.done [1332,239,394,287,473,620,574])))
private theorem test225d9 : verify pool buyer (upper buyer) 225 9 path225d9=true := by decide +kernel
theorem proof225d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 225 (2^9) :=
  NativeUpperPathAPI.sound inv fund test225d9
private def path481d9 : Tree := (.fork (.done [1706,243,1152,1696,919])
(.fork (.done [897,1599,545,1023,287,473,752,1109])
(.done [1473,1109])))
private theorem test481d9 : verify pool buyer (upper buyer) 481 9 path481d9=true := by decide +kernel
theorem proof481d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 481 (2^9) :=
  NativeUpperPathAPI.sound inv fund test481d9
private def path17d7 : Tree := (.fork (.fork (.done [1332,239,1599,1213])
(.fork (.done [1518,1599,1213])
(.done [1332,239,896,1554,1624,883,656,169,1035,1324])))
(.fork (.fork (.done [1483,1444,1034,168,657,933])
(.fork (.done [1483,1748,975,1140,626,1428,765,933])
(.done [1483,1491,1384,782,933])))
(.fork (.done [1490,689,1324])
(.done [897,361,1336,1128,1532]))))
private theorem test17d7 : verify pool buyer (upper buyer) 17 7 path17d7=true := by decide +kernel
theorem proof17d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 17 (2^7) :=
  NativeUpperPathAPI.sound inv fund test17d7
private def path81d7 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [834,640,1738,707,1574])
(.done [834,1160,1071,1027,1769,90,1541,1613]))
(.done [883,933]))
(.done [1332,239,1699,1600,242,1707]))
(.done [1306,239]))
(.done [1332,239,226,1194,1541,1613]))
(.fork (.fork (.fork (.done [897,242,1707])
(.done [634,1565,1536,227,1472]))
(.done [1332,239,1320,1620]))
(.done [1332,239])))
private theorem test81d7 : verify pool buyer (upper buyer) 81 7 path81d7=true := by decide +kernel
theorem proof81d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 81 (2^7) :=
  NativeUpperPathAPI.sound inv fund test81d7
end CollatzConjecture.NativeLowerClockBookForest
