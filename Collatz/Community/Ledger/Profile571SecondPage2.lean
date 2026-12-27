import Collatz.Community.Ledger.Profile571SecondForms
namespace CollatzConjecture.Profile571SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile571SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path45d6 : Tree := (.fork (.done [660,329,1235,1367,1369])
(.fork (.fork (.fork (.done [890,253,402,660,329])
(.done [890,986,281,585,351]))
(.fork (.fork (.done [914,269,1102,937])
(.done [890,253,402,660,329]))
(.done [890,253,402,1057,1103,134,942])))
(.fork (.done [890,253,402,660,329])
(.done [890,253,402,1057,296]))))
private theorem test45d6 : verify pool buyer (upper buyer) 45 6 path45d6=true := by decide +kernel
theorem proof45d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 45 (2^6) :=
  NativeUpperPathAPI.sound inv fund test45d6
private def path29d6 : Tree := (.fork (.fork (.done [890,253,402,1057,1083,580])
(.fork (.fork (.done [890,253,402,754,1163,1082])
(.done [720,473,954,416,1082]))
(.done [303,305,489,350,269,22,100,1082])))
(.fork (.done [890,253,402,660,329,269,22,100,580])
(.fork (.fork (.fork (.fork (.done [517,69,1374,1063,727,848])
(.done [303,305,100,1082]))
(.done [801,703,225,350,416,100,1082]))
(.fork (.fork (.fork (.done [517,1177,951,430])
(.done [914,712,296]))
(.done [517,1177,951,189]))
(.fork (.done [914,712,350,258,389])
(.done [914,712,350,416,100,1082]))))
(.done [303,305,489,350,593,548]))))
private theorem test29d6 : verify pool buyer (upper buyer) 29 6 path29d6=true := by decide +kernel
theorem proof29d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 29 (2^6) :=
  NativeUpperPathAPI.sound inv fund test29d6
private def path61d7 : Tree := (.fork (.fork (.done [1057,100,580])
(.done [754,1060,528,110,457]))
(.done [1122,179,445,1230,1083,580]))
private theorem test61d7 : verify pool buyer (upper buyer) 61 7 path61d7=true := by decide +kernel
theorem proof61d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 61 (2^7) :=
  NativeUpperPathAPI.sound inv fund test61d7
private def path125d8 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1133,1161,95])
(.done [1057,1083,580]))
(.done [1057,22,580]))
(.done [754,1060,528,110,457]))
(.fork (.fork (.fork (.done [660,329,1235,1367,1369,904,1111])
(.done [517,1270,943,110,457]))
(.done [660,329,1235,1367,1369,1010,775,904,1111]))
(.fork (.done [1304,577,528,110,457])
(.done [660,329,416,100,580]))))
(.fork (.done [754,1060,528,110,457])
(.fork (.fork (.done [1057])
(.done [761,430]))
(.done [1057,100,580]))))
private theorem test125d8 : verify pool buyer (upper buyer) 125 8 path125d8=true := by decide +kernel
theorem proof125d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 125 (2^8) :=
  NativeUpperPathAPI.sound inv fund test125d8
private def path253d8 : Tree := (.fork (.fork (.done [1057,22,100,580])
(.done [660,329,727,325]))
(.fork (.done [1057,1083,580])
(.fork (.done [420,943,845,1082])
(.done [761,430,775]))))
private theorem test253d8 : verify pool buyer (upper buyer) 253 8 path253d8=true := by decide +kernel
theorem proof253d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 253 (2^8) :=
  NativeUpperPathAPI.sound inv fund test253d8
private def path3d6 : Tree := (.fork (.fork (.done [303,366,1154,1057,710,1079,268])
(.done [303,366,1154,1057,936,1163]))
(.fork (.fork (.done [766,173,1057,1215,1079,268])
(.fork (.fork (.done [914,575,754,936,1163])
(.done [890,739,1057,36,23,84,652,95,101,637]))
(.done [914,592])))
(.fork (.done [914,592])
(.fork (.fork (.done [890,951])
(.done [890,375,1057,1289,1346,696,1164]))
(.fork (.fork (.fork (.done [914,984,151,866])
(.fork (.done [914,592,416,1083])
(.done [914,952])))
(.done [890,951]))
(.done [1091,1057,936,1061,1163]))))))
private theorem test3d6 : verify pool buyer (upper buyer) 3 6 path3d6=true := by decide +kernel
theorem proof3d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3 (2^6) :=
  NativeUpperPathAPI.sound inv fund test3d6
private def path35d7 : Tree := (.fork (.fork (.done [890,739,336,691,596,724,727,360,637])
(.fork (.fork (.done [766,173,1001,1283,1163])
(.done [766,173,1057,297,268]))
(.fork (.done [766,173,1032,733,1079,268])
(.fork (.done [766,173,1343,1026,696,1164])
(.done [766,173,1057,297,268])))))
(.fork (.fork (.fork (.done [890,1172,517,1057,575,1374,1296,391,643,1043])
(.done [303]))
(.done [303,296,575,1374,1296]))
(.done [890,986,850,1376,786,283,1344,203,166,1061,1163])))
private theorem test35d7 : verify pool buyer (upper buyer) 35 7 path35d7=true := by decide +kernel
theorem proof35d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 35 (2^7) :=
  NativeUpperPathAPI.sound inv fund test35d7
private def path99d7 : Tree := (.fork (.fork (.done [914,592])
(.done [766,173,1057,1162,1060,210,1164]))
(.fork (.fork (.fork (.done [620,1254,1057,215,871,592])
(.fork (.done [890,739,575,1374,391,254,985,592])
(.done [914,592])))
(.done [766,173,1057,1215,210,1164]))
(.done [890,1252,277,104,102,1057,1162,1060,268])))
private theorem test99d7 : verify pool buyer (upper buyer) 99 7 path99d7=true := by decide +kernel
theorem proof99d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 99 (2^7) :=
  NativeUpperPathAPI.sound inv fund test99d7
private def path19d5 : Tree := (.fork (.fork (.fork (.done [1032,733,268])
(.done [338,274,120,75,473,1140,1117,754,943,457]))
(.fork (.fork (.done [1032,733,1061,1163])
(.done [179,445,974,230,575,727,360,637]))
(.done [179,445,974,1057,727,360,637])))
(.done [914,592]))
private theorem test19d5 : verify pool buyer (upper buyer) 19 5 path19d5=true := by decide +kernel
theorem proof19d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 19 (2^5) :=
  NativeUpperPathAPI.sound inv fund test19d5
private def path11d4 : Tree := (.fork (.fork (.fork (.fork (.done [374,951,430,161,592])
(.done [303,305,741,1280,575,1374,1296,1043,592]))
(.done [374,951,189]))
(.done [890,253,402,1184,674,751,1057,937,1214,1162,1060,210,1164]))
(.fork (.fork (.fork (.done [766,173,1057,755,727,944,268])
(.done [914,850,1376]))
(.fork (.done [914])
(.done [766,173,1057,268])))
(.done [766,173,1057,937,1214,575,754,1061,1163])))
private theorem test11d4 : verify pool buyer (upper buyer) 11 4 path11d4=true := by decide +kernel
theorem proof11d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 11 (2^4) :=
  NativeUpperPathAPI.sound inv fund test11d4
private def path7d4 : Tree := (.fork (.fork (.fork (.done [918,921,621,172,485,444,178,374,1055,317,56,504,351,296])
(.done [918,587,1319,485,444,178,374,1055,317,56,504,351,296]))
(.fork (.done [890,1084,577,660,329])
(.done [1321,1057,351,296,660,329])))
(.fork (.fork (.fork (.done [890,678,1275,1333,338,362,660,329])
(.done [914,1376,575,660,329]))
(.done [179,445,974,1321,1057,937,1214]))
(.fork (.done [988,180,374,1055,317,56,504,1061,1163,268])
(.done [890,1084,577,1118,177,608,339,1057,937,1214,1061,1163,268]))))
private theorem test7d4 : verify pool buyer (upper buyer) 7 4 path7d4=true := by decide +kernel
theorem proof7d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7 (2^4) :=
  NativeUpperPathAPI.sound inv fund test7d4
private def path15d4 : Tree := (.fork (.fork (.done [914,763,952,310,592])
(.fork (.done [890,1084,577,363,574,952,310,592])
(.fork (.done [890,1125,405,471,229])
(.done [890,1084,577,574,952,310]))))
(.fork (.fork (.fork (.done [303,305,489,952,310,592])
(.done [890,1125,405,1057,755,952,310,592]))
(.done [303,305,489,268]))
(.fork (.fork (.done [1094,1057,1288,1061,1163])
(.done [303,305,489,1276,1188,268]))
(.done [303,305,489,952,310,592]))))
private theorem test15d4 : verify pool buyer (upper buyer) 15 4 path15d4=true := by decide +kernel
theorem proof15d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 15 (2^4) :=
  NativeUpperPathAPI.sound inv fund test15d4
end CollatzConjecture.Profile571SecondForest
