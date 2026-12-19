import Collatz.Community.Ledger.Profile571SecondForms
namespace CollatzConjecture.Profile571SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile571SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path1910d12 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [890,727,84,656])
(.fork (.done [890,1057,22,239,1360,95])
(.done [890,727,95])))
(.done [890,727,37]))
(.fork (.done [519,838,1220,23,95])
(.fork (.done [1050,592,100,844,651,1225,95])
(.done [890,739,727,37]))))
(.done [890,739,1057,1220,239,325]))
(.fork (.fork (.fork (.done [406,615,358,95])
(.done [890,739,1057,1220,95]))
(.done [1050,592,416,95]))
(.fork (.done [890,1057,1220,239,325])
(.done [890,1057,1220,23,237,1196,95]))))
(.done [890,739,578,570,1077,457]))
private theorem test1910d12 : verify pool buyer (upper buyer) 1910 12 path1910d12=true := by decide +kernel
theorem proof1910d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1910 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1910d12
private def path3958d12 : Tree := (.fork (.done [1021,489,573,1005,1220,239,325])
(.fork (.fork (.fork (.fork (.fork (.done [489,1358,656])
(.done [890,739,727,37]))
(.done [406,1077,457]))
(.done [890,739,727,360,637]))
(.fork (.fork (.done [890,739,592,239,1360,37])
(.done [890,739,1057,696,37]))
(.done [890,739,1057,66,457])))
(.fork (.fork (.fork (.done [914,838,1220,773,95])
(.fork (.done [810,1057,1220,23,95])
(.done [810,1057,22,239,95])))
(.fork (.done [810,1057,1220,239,37])
(.done [974,623,248,239,95])))
(.done [406,695,1077,457]))))
private theorem test3958d12 : verify pool buyer (upper buyer) 3958 12 path3958d12=true := by decide +kernel
theorem proof3958d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3958 (2^12) :=
  NativeUpperPathAPI.sound inv fund test3958d12
private def path246d10 : Tree := (.fork (.fork (.done [297,507,83,533,581,101,95])
(.done [297,507,573,1005,1220,23,457]))
(.fork (.done [1057,1077,1079,95])
(.fork (.done [1057,283,23,134,457])
(.done [414,283,23,457]))))
private theorem test246d10 : verify pool buyer (upper buyer) 246 10 path246d10=true := by decide +kernel
theorem proof246d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 246 (2^10) :=
  NativeUpperPathAPI.sound inv fund test246d10
private def path758d12 : Tree := (.fork (.fork (.done [414,1079,95])
(.done [890,1084,577,592,416]))
(.fork (.fork (.done [297,575,592,416])
(.fork (.done [926,1137,101,95])
(.done [745,23,95])))
(.fork (.done [414,1079,95])
(.done [578,239,37,101,95]))))
private theorem test758d12 : verify pool buyer (upper buyer) 758 12 path758d12=true := by decide +kernel
theorem proof758d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 758 (2^12) :=
  NativeUpperPathAPI.sound inv fund test758d12
private def path2806d13 : Tree := (.fork (.fork (.fork (.done [297,507,66,1135,41,95])
(.fork (.done [297,384,41,95])
(.done [926,1230,829,848,581,441])))
(.fork (.fork (.done [727,944,213,101,95])
(.done [297,773,464,639,95]))
(.done [414,773,213,101,95])))
(.fork (.fork (.fork (.fork (.done [303,626])
(.fork (.done [414,1080,711,95])
(.done [1350,982,1083,95])))
(.done [414,239,1083,441]))
(.done [1057,483,66,1225,457]))
(.fork (.fork (.fork (.done [414,283,83,242])
(.done [1350,982,95]))
(.done [914,870,508,658]))
(.fork (.done [1350,982,95])
(.done [1057,483,83,242])))))
private theorem test2806d13 : verify pool buyer (upper buyer) 2806 13 path2806d13=true := by decide +kernel
theorem proof2806d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2806 (2^13) :=
  NativeUpperPathAPI.sound inv fund test2806d13
private def path6902d13 : Tree := (.done [414,1079,95])
private theorem test6902d13 : verify pool buyer (upper buyer) 6902 13 path6902d13=true := by decide +kernel
theorem proof6902d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6902 (2^13) :=
  NativeUpperPathAPI.sound inv fund test6902d13
private def path1782d11 : Tree := (.done [1001,1339,575,592,23,134,457])
private theorem test1782d11 : verify pool buyer (upper buyer) 1782 11 path1782d11=true := by decide +kernel
theorem proof1782d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1782 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1782d11
private def path502d9 : Tree := (.done [414,283,573,1005,1220,23,84,847,457])
private theorem test502d9 : verify pool buyer (upper buyer) 502 9 path502d9=true := by decide +kernel
theorem proof502d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 502 (2^9) :=
  NativeUpperPathAPI.sound inv fund test502d9
private def path14d5 : Tree := (.fork (.done [890,424,365,299,594,1326,1269,558,56,504,1057,1284,1283,268])
(.fork (.done [1275,1333,1057,1284,769,268])
(.done [406,841,1284,769,268])))
private theorem test14d5 : verify pool buyer (upper buyer) 14 5 path14d5=true := by decide +kernel
theorem proof14d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 14 (2^5) :=
  NativeUpperPathAPI.sound inv fund test14d5
private def path30d9 : Tree := (.fork (.done [890,986,575,1374,162,1232])
(.fork (.fork (.done [303,305,1006,1031,789,457])
(.fork (.done [303,305,937])
(.done [406,1056,727,944,790,19,463,580])))
(.fork (.fork (.done [724,131,1133,756,789,457])
(.fork (.done [6,727,21])
(.done [890,739,23,84,1359,100])))
(.fork (.fork (.done [890,739,297,592,1369,581,1362,441])
(.fork (.fork (.done [502,682,1109,457])
(.done [986,775,1369,1110]))
(.done [890,986,775,1369,326])))
(.fork (.done [914,775,1369,326])
(.done [6,1133,756,789,457]))))))
private theorem test30d9 : verify pool buyer (upper buyer) 30 9 path30d9=true := by decide +kernel
theorem proof30d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 30 (2^9) :=
  NativeUpperPathAPI.sound inv fund test30d9
private def path286d9 : Tree := (.fork (.fork (.fork (.done [890,739,590,1223,709])
(.done [890,739,1133,23,460,847,1225,457]))
(.done [303,305,686,865]))
(.done [890,739,297,592,1366,1234,384,1107,235,1135,457]))
private theorem test286d9 : verify pool buyer (upper buyer) 286 9 path286d9=true := by decide +kernel
theorem proof286d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 286 (2^9) :=
  NativeUpperPathAPI.sound inv fund test286d9
private def path158d8 : Tree := (.fork (.fork (.fork (.done [406,1056,1356,942,457])
(.fork (.done [303,305,23,460,847,135,457])
(.done [406,1056,727,944,457])))
(.fork (.fork (.fork (.fork (.fork (.done [406,211,1134,942])
(.done [1268,727,944,37]))
(.done [406,506,457]))
(.fork (.done [406,283,1220,23,460,135,457])
(.done [1268,727,944,21])))
(.done [1268,727,944,1083,36,21]))
(.done [406,1056,727,944,457])))
(.fork (.done [406,1342,727,944,457])
(.fork (.done [914,1139,754,592,581])
(.done [914,1139,754,592,581,457]))))
private theorem test158d8 : verify pool buyer (upper buyer) 158 8 path158d8=true := by decide +kernel
theorem proof158d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 158 (2^8) :=
  NativeUpperPathAPI.sound inv fund test158d8
private def path94d7 : Tree := (.fork (.done [1032,733,457])
(.fork (.fork (.done [406,1342,230,592,1198])
(.fork (.fork (.done [890,1084,604,904,1111])
(.fork (.done [502])
(.done [890,1084,676])))
(.fork (.fork (.done [890,1084,676,23,637])
(.done [890,1084,676,1008,1111]))
(.fork (.done [406,1342,727,944,465,467,848])
(.done [890,1084,160,431])))))
(.done [1032,733])))
private theorem test94d7 : verify pool buyer (upper buyer) 94 7 path94d7=true := by decide +kernel
theorem proof94d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 94 (2^7) :=
  NativeUpperPathAPI.sound inv fund test94d7
end CollatzConjecture.Profile571SecondForest

namespace CollatzConjecture.Profile571SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile571SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path62d10 : Tree := (.done [727,37])
private theorem test62d10 : verify pool buyer (upper buyer) 62 10 path62d10=true := by decide +kernel
theorem proof62d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 62 (2^10) :=
  NativeUpperPathAPI.sound inv fund test62d10
private def path574d11 : Tree := (.fork (.fork (.fork (.done [406,843,727,1083,844,1225,457])
(.fork (.fork (.fork (.fork (.done [406,843,727])
(.done [914,873,758]))
(.done [890,739,581,101,655,457]))
(.fork (.done [1230,1082])
(.done [303,305,758])))
(.fork (.done [406,843,727])
(.done [914,1139,754,758]))))
(.done [890,739,556,134,457]))
(.done [406,843,1370,23,84,862,95]))
private theorem test574d11 : verify pool buyer (upper buyer) 574 11 path574d11=true := by decide +kernel
theorem proof574d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 574 (2^11) :=
  NativeUpperPathAPI.sound inv fund test574d11
private def path1598d11 : Tree := (.fork (.done [1032,733,942,134,457])
(.fork (.fork (.done [406,843,727,19,771])
(.done [890,739,1129,498]))
(.fork (.done [914,1139,574,23,84,862,95])
(.fork (.done [890,739,1129,498,19,771])
(.fork (.done [890,739,1129,498])
(.done [303,305,788,100,580]))))))
private theorem test1598d11 : verify pool buyer (upper buyer) 1598 11 path1598d11=true := by decide +kernel
theorem proof1598d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1598 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1598d11
private def path318d9 : Tree := (.fork (.fork (.done [914,1139,1374,1063,328,326,23,656])
(.done [727,37,134,457]))
(.fork (.fork (.fork (.done [1343,1283,592,416])
(.done [1032,733]))
(.done [802,1140,311,23,656]))
(.done [1230,583])))
private theorem test318d9 : verify pool buyer (upper buyer) 318 9 path318d9=true := by decide +kernel
theorem proof318d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 318 (2^9) :=
  NativeUpperPathAPI.sound inv fund test318d9
private def path190d9 : Tree := (.fork (.done [406,843,727,37])
(.fork (.fork (.done [406,843,727,944,457])
(.fork (.done [890,1084,592,416,943,95])
(.done [481,727,239,457])))
(.fork (.fork (.done [406,843,727,37,457])
(.done [303,305,489,457]))
(.done [406,843,727,944,638,457]))))
private theorem test190d9 : verify pool buyer (upper buyer) 190 9 path190d9=true := by decide +kernel
theorem proof190d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 190 (2^9) :=
  NativeUpperPathAPI.sound inv fund test190d9
private def path446d12 : Tree := (.done [727,134,457])
private theorem test446d12 : verify pool buyer (upper buyer) 446 12 path446d12=true := by decide +kernel
theorem proof446d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 446 (2^12) :=
  NativeUpperPathAPI.sound inv fund test446d12
private def path2494d13 : Tree := (.fork (.fork (.fork (.fork (.done [890,739,384,307])
(.done [890,739,23,92,95]))
(.done [890,739,23,84,95]))
(.done [406,283,506,1197,95]))
(.fork (.fork (.fork (.fork (.done [1230])
(.done [406,1079,1226,21]))
(.done [914,197,592,416,122,325]))
(.fork (.fork (.done [406,457])
(.done [401,727,848,122,325]))
(.done [401,727,944,457])))
(.done [890,739,384,307])))
private theorem test2494d13 : verify pool buyer (upper buyer) 2494 13 path2494d13=true := by decide +kernel
theorem proof2494d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2494 (2^13) :=
  NativeUpperPathAPI.sound inv fund test2494d13
private def path6590d15 : Tree := (.fork (.fork (.done [914,1110,122,325])
(.fork (.done [624,459,95])
(.done [624,1370,581,101,238,37])))
(.fork (.fork (.fork (.done [406,387,581,101,19,771])
(.fork (.fork (.done [622,532,829])
(.done [406,387,581]))
(.done [406,387,581,101,1361,238,37])))
(.fork (.done [406,843,459,1361,238,37])
(.fork (.done [406,1198,581,101,325])
(.done [1230,12]))))
(.done [406,843,459,95])))
private theorem test6590d15 : verify pool buyer (upper buyer) 6590 15 path6590d15=true := by decide +kernel
theorem proof6590d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6590 (2^15) :=
  NativeUpperPathAPI.sound inv fund test6590d15
private def path22974d15 : Tree := (.fork (.done [156,486,727,943,95])
(.fork (.fork (.fork (.fork (.done [406,849,101,95])
(.done [1329,1223,95]))
(.fork (.fork (.done [1329,1223,95])
(.done [406,849,101,95]))
(.fork (.done [792,5])
(.done [406,849,466,95]))))
(.done [406,581,101,19,95]))
(.fork (.fork (.done [914,849,1226,21])
(.done [406,1293,1225,95]))
(.fork (.done [406,581,19,95])
(.done [156,486,459,95])))))
private theorem test22974d15 : verify pool buyer (upper buyer) 22974 15 path22974d15=true := by decide +kernel
theorem proof22974d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 22974 (2^15) :=
  NativeUpperPathAPI.sound inv fund test22974d15
private def path14782d14 : Tree := (.fork (.fork (.done [406,843,727,36,239,325])
(.fork (.fork (.fork (.done [1230,848,581,829])
(.done [1230,848,581,37]))
(.done [156,23,942,1108,1225,95]))
(.fork (.done [1183,727,848,581,829])
(.done [914,197,1289,1135,95]))))
(.done [914,197,1289,95]))
private theorem test14782d14 : verify pool buyer (upper buyer) 14782 14 path14782d14=true := by decide +kernel
theorem proof14782d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 14782 (2^14) :=
  NativeUpperPathAPI.sound inv fund test14782d14
private def path1470d11 : Tree := (.done [156,810,727,134,95])
private theorem test1470d11 : verify pool buyer (upper buyer) 1470 11 path1470d11=true := by decide +kernel
theorem proof1470d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1470 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1470d11
private def path958d11 : Tree := (.fork (.fork (.done [406,483,1060,902,817,457])
(.fork (.done [890,739,592,1198,849,101,457])
(.done [727,134,95])))
(.fork (.done [156,929,727,134,95])
(.fork (.done [156,929,727,581,101,457])
(.done [156,929,727,134,93,656]))))
private theorem test958d11 : verify pool buyer (upper buyer) 958 11 path958d11=true := by decide +kernel
theorem proof958d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 958 (2^11) :=
  NativeUpperPathAPI.sound inv fund test958d11
private def path1982d15 : Tree := (.fork (.fork (.done [1268,727,828,441])
(.fork (.done [1268,727,944])
(.fork (.fork (.fork (.done [890,739,23,457])
(.done [248,944,639,947,457]))
(.done [248,386,508,658]))
(.fork (.done [890,739,23,457])
(.done [1391,592,442,112,1229])))))
(.fork (.done [1268,727,944,639,947,457])
(.fork (.done [1268,727,944,457])
(.done [1230,112,1229]))))
private theorem test1982d15 : verify pool buyer (upper buyer) 1982 15 path1982d15=true := by decide +kernel
theorem proof1982d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1982 (2^15) :=
  NativeUpperPathAPI.sound inv fund test1982d15
private def path18366d15 : Tree := (.fork (.fork (.fork (.done [914,197,23,84,862,95])
(.done [914,197,23,457]))
(.fork (.done [914,197,532,441])
(.fork (.done [914,197,23,457])
(.fork (.done [375,23,84,862,95])
(.fork (.done [375,548,828,1229])
(.fork (.done [890,986,1232])
(.done [375,384,95])))))))
(.done [156,929,727,828,441]))
private theorem test18366d15 : verify pool buyer (upper buyer) 18366 15 path18366d15=true := by decide +kernel
theorem proof18366d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 18366 (2^15) :=
  NativeUpperPathAPI.sound inv fund test18366d15
private def path10174d14 : Tree := (.done [406,843,727,134,457])
private theorem test10174d14 : verify pool buyer (upper buyer) 10174 14 path10174d14=true := by decide +kernel
theorem proof10174d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 10174 (2^14) :=
  NativeUpperPathAPI.sound inv fund test10174d14
private def path6078d13 : Tree := (.fork (.done [1268,727,828,441])
(.fork (.fork (.fork (.fork (.done [890,739,384,1225,457])
(.fork (.done [792,1229])
(.fork (.fork (.done [1230])
(.fork (.fork (.done [737,532,441])
(.done [1230,829,360,125,457]))
(.done [1230,829,1108,1225,457])))
(.done [890,814,838,100,441]))))
(.done [156,929,727,828,1229]))
(.done [375,23,457]))
(.done [890,739,532,441])))
private theorem test6078d13 : verify pool buyer (upper buyer) 6078 13 path6078d13=true := by decide +kernel
theorem proof6078d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6078 (2^13) :=
  NativeUpperPathAPI.sound inv fund test6078d13
end CollatzConjecture.Profile571SecondForest

namespace CollatzConjecture.Profile571SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile571SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path4030d12 : Tree := (.done [406,843,727,134,95])
private theorem test4030d12 : verify pool buyer (upper buyer) 4030 12 path4030d12=true := by decide +kernel
theorem proof4030d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4030 (2^12) :=
  NativeUpperPathAPI.sound inv fund test4030d12
private def path126d7 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [303,305,1057,483,457])
(.fork (.done [724,297,1289,1218])
(.done [303,305,1350,1163])))
(.done [406,841,1283,592,416,581,101,457]))
(.done [344,489,692,490,592,416]))
(.done [914,197,1289,1218,1163,23,656]))
(.fork (.fork (.done [303,305,937,457])
(.fork (.fork (.done [406,843,727,37,457])
(.done [406,843,727,37]))
(.done [406,843,727,457])))
(.fork (.fork (.done [303,305,937,788,1079,95])
(.done [303,305,755,592,1198,23,95]))
(.fork (.done [1032,733,457])
(.fork (.done [303,305,755,592,416])
(.done [406,843,459,135,457]))))))
private theorem test126d7 : verify pool buyer (upper buyer) 126 7 path126d7=true := by decide +kernel
theorem proof126d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 126 (2^7) :=
  NativeUpperPathAPI.sound inv fund test126d7
private def path1d6 : Tree := (.fork (.fork (.done [374,1055,302,338,544,971,473,46,1088,754,1060])
(.done [766,133,422,1206,128,476,1044,705,432,821,1088,754,1060]))
(.fork (.fork (.fork (.done [914,712,269,1083,580,371])
(.fork (.done [468,161,592,23,95])
(.done [914,712,269,23,95])))
(.done [914,712,269,95]))
(.fork (.fork (.done [914,712,592,23,95])
(.done [914,712,269,95]))
(.fork (.done [890,253,402,660,326,581,844,651,95])
(.done [914,712,269,942])))))
private theorem test1d6 : verify pool buyer (upper buyer) 1 6 path1d6=true := by decide +kernel
theorem proof1d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1 (2^6) :=
  NativeUpperPathAPI.sound inv fund test1d6
private def path33d7 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [97,974,1057,1083,101,95])
(.fork (.done [766,173,1057])
(.done [914,712,152,1114])))
(.fork (.done [374,1334,933])
(.done [374,1334,1154,376,1112])))
(.done [374,927,993,154,376,1112,548,759]))
(.done [890,1230,23,134,457]))
(.done [312,744,303,317,504,1388,73,1146,765,1089,1067,668,754,1060]))
private theorem test33d7 : verify pool buyer (upper buyer) 33 7 path33d7=true := by decide +kernel
theorem proof33d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 33 (2^7) :=
  NativeUpperPathAPI.sound inv fund test33d7
private def path97d7 : Tree := (.fork (.fork (.done [890,1334,1154,351,358,936])
(.fork (.done [890,1137,112,1082,23,134,457])
(.fork (.fork (.done [766,133,269,788,733,1295,307])
(.done [890,248,371]))
(.done [766,133,269,134,457]))))
(.fork (.fork (.fork (.fork (.done [918,921,269,1083,580,371])
(.done [918,921,727,360,637]))
(.fork (.fork (.done [918,921,727,360,637])
(.done [1188,269,100,580,371]))
(.done [918,921,269,1036,95])))
(.done [374,951,535]))
(.done [374,248,371])))
private theorem test97d7 : verify pool buyer (upper buyer) 97 7 path97d7=true := by decide +kernel
theorem proof97d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 97 (2^7) :=
  NativeUpperPathAPI.sound inv fund test97d7
private def path17d5 : Tree := (.fork (.done [1090,179,445,303,305,1097,836,1157,297,683,185,784,753,936])
(.fork (.fork (.fork (.fork (.done [918,921,754,1060,581,134,95])
(.fork (.done [890,140,822,156,376,1042])
(.done [918,921,754,1060])))
(.fork (.done [918,921,754,1060])
(.done [914,1114,1113,1042])))
(.fork (.done [374,1391,854,1088,351,936,727,944,580,593,1042])
(.done [890,896,262,613,754,1060])))
(.fork (.done [1090,423,754,1060,461,637])
(.fork (.fork (.done [890,140,822,156,376,1112,1042])
(.fork (.done [831,776,853,590,418,877,70,574])
(.fork (.done [374,248,759])
(.done [374,248,580,431,593,1042]))))
(.done [374,588,479,1021,376,1112,215])))))
private theorem test17d5 : verify pool buyer (upper buyer) 17 5 path17d5=true := by decide +kernel
theorem proof17d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 17 (2^5) :=
  NativeUpperPathAPI.sound inv fund test17d5
private def path9d5 : Tree := (.fork (.fork (.done [890,408,595,992,747,911,303,1279,118,888,1129,297,350,454,1351,952,310,676])
(.fork (.done [155,1178,1271,623,1334,8,933])
(.fork (.done [914,712,1350,982,100,580])
(.done [1209,975,187,1349,755,1374,1296,24,1062]))))
(.fork (.fork (.done [914,712,609,1119,472,754,1060,983,1351,1235,1367,1369])
(.done [890,253,402,994,730,28,1127,436,303,305,1191,888,936,983,1351,1235,1367,1369]))
(.fork (.done [1320,975,376,76,676])
(.fork (.done [890,782,1023,376,76,676,774])
(.fork (.done [68,1177,802,1374,1296])
(.done [351,683]))))))
private theorem test9d5 : verify pool buyer (upper buyer) 9 5 path9d5=true := by decide +kernel
theorem proof9d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 9 (2^5) :=
  NativeUpperPathAPI.sound inv fund test9d5
private def path25d6 : Tree := (.fork (.fork (.done [890,253,402,889,504,754,1060,942])
(.done [890,253,402,889,504,269,711,942]))
(.done [890,435,264,1264,97,444,178,1091,374,588,963,1397,303,305,198,426,297,350,1377,875,689,1375,1057,1284,769,23,460,656]))
private theorem test25d6 : verify pool buyer (upper buyer) 25 6 path25d6=true := by decide +kernel
theorem proof25d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 25 (2^6) :=
  NativeUpperPathAPI.sound inv fund test25d6
private def path57d9 : Tree := (.done [890,253,402,1056,754,1060,580])
private theorem test57d9 : verify pool buyer (upper buyer) 57 9 path57d9=true := by decide +kernel
theorem proof57d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 57 (2^9) :=
  NativeUpperPathAPI.sound inv fund test57d9
private def path313d10 : Tree := (.fork (.fork (.done [890,253,402,936,483,942])
(.fork (.fork (.done [890,1252,889,680,269,457])
(.fork (.fork (.fork (.done [1252,889])
(.done [914,379,1110,1010]))
(.fork (.done [890,1084,689,1062,548,942])
(.done [914,379,254,48])))
(.done [1012,149,269,95])))
(.done [890,1252,936,483,1083])))
(.fork (.fork (.fork (.done [914,379,459,457])
(.fork (.done [914,379,727,360,637])
(.fork (.done [890,678,1230,22])
(.fork (.done [918,884,754])
(.done [914,379,664,273])))))
(.done [914,379,1061,22]))
(.done [890,253,402,936,483,1083])))
private theorem test313d10 : verify pool buyer (upper buyer) 313 10 path313d10=true := by decide +kernel
theorem proof313d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 313 (2^10) :=
  NativeUpperPathAPI.sound inv fund test313d10
private def path825d10 : Tree := (.fork (.done [1273,303,888,713,727,944,134,457])
(.fork (.done [29,183,1331,269,711,134,457])
(.done [766,173,893,713,393,160,44,209])))
private theorem test825d10 : verify pool buyer (upper buyer) 825 10 path825d10=true := by decide +kernel
theorem proof825d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 825 (2^10) :=
  NativeUpperPathAPI.sound inv fund test825d10
private def path185d8 : Tree := (.done [890,1252,855,1390,1334,8,933,489,317,504,713,328])
private theorem test185d8 : verify pool buyer (upper buyer) 185 8 path185d8=true := by decide +kernel
theorem proof185d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 185 (2^8) :=
  NativeUpperPathAPI.sound inv fund test185d8
private def path121d7 : Tree := (.fork (.done [890,253,402,936,580])
(.fork (.done [1256,803,1334,8,933,936,431,189,161,311,953,1235,1367,1369])
(.fork (.fork (.done [890,303,888,269,22])
(.fork (.done [1015,1306,1374])
(.fork (.done [914,1043,1282])
(.done [1145,99,895,376]))))
(.fork (.done [914,431,189,161,676])
(.fork (.fork (.fork (.done [914,712,1282,593,676])
(.done [914,870,592]))
(.done [914,712,269,22]))
(.fork (.done [170,225,494,176,717,700,511])
(.fork (.done [831,149,1374])
(.done [914,712,269,22]))))))))
private theorem test121d7 : verify pool buyer (upper buyer) 121 7 path121d7=true := by decide +kernel
theorem proof121d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 121 (2^7) :=
  NativeUpperPathAPI.sound inv fund test121d7
end CollatzConjecture.Profile571SecondForest

namespace CollatzConjecture.Profile571SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile571SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path5d7 : Tree := (.done [406,648,1340,1003,1056,754,1060,1083,580])
private theorem test5d7 : verify pool buyer (upper buyer) 5 7 path5d7=true := by decide +kernel
theorem proof5d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5 (2^7) :=
  NativeUpperPathAPI.sound inv fund test5d7
private def path69d10 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1383,1204,269,95])
(.fork (.done [516,482,945,457])
(.done [1383,1204,269,457])))
(.done [303,725,754,1082]))
(.done [890,253,402,1057,457]))
(.fork (.done [990,927,754,1082])
(.fork (.fork (.fork (.done [575,1167,1110])
(.done [914,712,459,135,95]))
(.fork (.done [516,563,467,848,581])
(.done [914,712,775])))
(.done [420,482,1368]))))
(.fork (.done [890,253,402,754,1082])
(.fork (.done [890,253,402,1374,727,1039])
(.fork (.done [965,927,1374,727,944,770,124,95])
(.fork (.done [965,927,761])
(.done [965,927,1374,727,944,581]))))))
private theorem test69d10 : verify pool buyer (upper buyer) 69 10 path69d10=true := by decide +kernel
theorem proof69d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 69 (2^10) :=
  NativeUpperPathAPI.sound inv fund test69d10
private def path581d10 : Tree := (.fork (.fork (.done [376,1112,459,85])
(.done [376,1112,459,135,461]))
(.done [890,253,402,754,1082]))
private theorem test581d10 : verify pool buyer (upper buyer) 581 10 path581d10=true := by decide +kernel
theorem proof581d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 581 (2^10) :=
  NativeUpperPathAPI.sound inv fund test581d10
private def path325d9 : Tree := (.done [303,1337,1230,1082])
private theorem test325d9 : verify pool buyer (upper buyer) 325 9 path325d9=true := by decide +kernel
theorem proof325d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 325 (2^9) :=
  NativeUpperPathAPI.sound inv fund test325d9
private def path197d8 : Tree := (.fork (.fork (.fork (.done [890,253,402,297])
(.done [376,1112,459,457]))
(.done [376,1112,1235,1367,1369]))
(.fork (.fork (.done [670,887,1374,676,1009])
(.fork (.fork (.done [516,315,1374,592])
(.done [303,305,489]))
(.fork (.fork (.done [1374,592])
(.done [778,351]))
(.done [754,1134,457]))))
(.done [914,459,457])))
private theorem test197d8 : verify pool buyer (upper buyer) 197 8 path197d8=true := by decide +kernel
theorem proof197d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 197 (2^8) :=
  NativeUpperPathAPI.sound inv fund test197d8
private def path37d6 : Tree := (.fork (.fork (.fork (.done [420,881,754,1060,1083,580])
(.done [444,178,1057,483,22,100,1082]))
(.fork (.fork (.fork (.done [351,1158,1219,1060,84,862,95])
(.fork (.fork (.done [991,1133,359,1079,1354,711,656])
(.fork (.done [991,754,1060,1083,580])
(.done [406,940,22,100,1082])))
(.fork (.done [406,940,22,100,1082])
(.done [991,754,1060,1083,580]))))
(.fork (.done [376,1112,727,944,100,580])
(.done [376,1112,727,848,581,1082])))
(.fork (.done [420,473,1089,754,1060,1083,580])
(.done [303,305,350,1057,483,22,100,1082]))))
(.fork (.done [406,843,1057,483,22,100,1082])
(.done [406,843,754,1060,1083,580])))
private theorem test37d6 : verify pool buyer (upper buyer) 37 6 path37d6=true := by decide +kernel
theorem proof37d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 37 (2^6) :=
  NativeUpperPathAPI.sound inv fund test37d6
private def path21d8 : Tree := (.fork (.fork (.done [406,939,601,574,1235,1367,1369,949,593,548,1365])
(.done [974,1057,461,100,1082]))
(.fork (.fork (.done [974,374,248,581,1082])
(.done [303,305,1370,107,161,676]))
(.fork (.done [918,921,1167,797,775,677,548,1365])
(.fork (.done [974,230,1235,1367,1369,593,676])
(.fork (.fork (.done [890,250,951,430])
(.done [974,351]))
(.done [974,423,1370,107]))))))
private theorem test21d8 : verify pool buyer (upper buyer) 21 8 path21d8=true := by decide +kernel
theorem proof21d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 21 (2^8) :=
  NativeUpperPathAPI.sound inv fund test21d8
private def path149d9 : Tree := (.fork (.fork (.fork (.done [303,305,483])
(.fork (.fork (.done [974,1210,1374])
(.done [340,1121,1374,592,1008]))
(.fork (.done [420,275,954])
(.fork (.done [974,1210,1374])
(.done [1093,1259,1374,676,1008])))))
(.done [303,305,483,100,1082]))
(.fork (.fork (.fork (.done [376])
(.done [248,759,727,944,461,1082]))
(.done [303,305,483,100,1082]))
(.fork (.fork (.done [496,448])
(.done [1391,854,754,1060]))
(.done [834,1048,172,472,1370,107,161]))))
private theorem test149d9 : verify pool buyer (upper buyer) 149 9 path149d9=true := by decide +kernel
theorem proof149d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 149 (2^9) :=
  NativeUpperPathAPI.sound inv fund test149d9
private def path405d9 : Tree := (.fork (.fork (.fork (.done [303,305,431])
(.fork (.done [376,548,581])
(.done [376,952,794,261,867])))
(.fork (.done [303,305,483,134,457])
(.fork (.done [303,305,431])
(.fork (.done [1383,1016,55,416,581])
(.done [303,305,758,581])))))
(.fork (.fork (.fork (.done [376,492,273])
(.fork (.done [303,305,483,85,1082])
(.done [974,1094,351])))
(.done [376,592,1198,1082]))
(.fork (.fork (.done [890,154,1177,1230,100,1082])
(.done [594,248,371]))
(.fork (.done [376,592,1082])
(.fork (.done [974,1094,351,1082])
(.done [96,374,248,371]))))))
private theorem test405d9 : verify pool buyer (upper buyer) 405 9 path405d9=true := by decide +kernel
theorem proof405d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 405 (2^9) :=
  NativeUpperPathAPI.sound inv fund test405d9
private def path85d7 : Tree := (.fork (.fork (.fork (.done [303,305,1061,755,574,269,85,22,100,1082])
(.done [303,305,574,416,22,100,1082]))
(.done [303,318,317,504,574,1235,1367,1369,593,676]))
(.fork (.fork (.fork (.done [303,305,574,713,870])
(.fork (.fork (.done [303,305,574,872,379])
(.done [914,379]))
(.done [375,666,1057,581,1082])))
(.done [303,305,351]))
(.fork (.done [801,475,818,1140,269,22,100,1082])
(.fork (.fork (.done [411,154,1177,951,430,161,592,904,1111])
(.done [406,1340,1003,161,592,904,1111]))
(.fork (.done [338,473,269])
(.done [338,959,954,676,904,1111]))))))
private theorem test85d7 : verify pool buyer (upper buyer) 85 7 path85d7=true := by decide +kernel
theorem proof85d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 85 (2^7) :=
  NativeUpperPathAPI.sound inv fund test85d7
private def path53d6 : Tree := (.fork (.fork (.done [890,1252,1251,1317,754,1060,1083,580])
(.done [890,253,402,351,256,754,1060,1083,580]))
(.done [303,305,489,317,504,754,1060,1083,580]))
private theorem test53d6 : verify pool buyer (upper buyer) 53 6 path53d6=true := by decide +kernel
theorem proof53d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 53 (2^6) :=
  NativeUpperPathAPI.sound inv fund test53d6
private def path13d6 : Tree := (.fork (.fork (.done [890,253,402,590,1242,689,1375,660,329,952,310,592])
(.done [303,318,680,269]))
(.fork (.fork (.done [660,329,952,310,592])
(.done [1057,350,269]))
(.fork (.fork (.fork (.done [420,362,269])
(.done [420,362,1370,161,592]))
(.fork (.fork (.done [420,362,1370,161,592])
(.done [890,814,498,269]))
(.fork (.done [890,739,806,269,23,460,942])
(.done [890,992,1057,296,942]))))
(.fork (.done [890,992,1057,350,269])
(.done [890,253,402,1057,100,580,759,1110])))))
private theorem test13d6 : verify pool buyer (upper buyer) 13 6 path13d6=true := by decide +kernel
theorem proof13d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 13 (2^6) :=
  NativeUpperPathAPI.sound inv fund test13d6
end CollatzConjecture.Profile571SecondForest
