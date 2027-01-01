import Collatz.Community.Ledger.WalletActualPolePrices
namespace CollatzConjecture.WalletPoleTerminalPrices
open OriginalMarkedOwner (tariff)
open RayPackedStock (Ready)
open ThreeHeightSixGateCertificates (Form Gate)
open Row314FootInterior (Receipt)
open Row314JointInterior (PathData)
open Row314StratifiedPrice (Floor)
open Row314LocalizedFootprints (LowDonors)
private theorem unit {a s : ℕ} (h : Ready a s) (z : ℕ) : tariff (a+s*z)=a+s*z := by
  obtain ⟨fl,row,nr,_⟩:=h z
  exact WalletLastPivotRank.stock_floor row nr fl
private theorem inside {rs : List Receipt} (book : PathData rs) (i : ℕ) (hi : i<rs.length)
    (a s : ℕ) (eq : a%rs[i].gate.form.slope=rs[i].gate.form.constant%rs[i].gate.form.slope ∧
        s%rs[i].gate.form.slope=0) (z : ℕ) : Floor LowDonors (a+s*z) := by
  refine .inl (.inr (.inl ⟨rs,book,rs[i],List.getElem_mem _,?_⟩))
  rw [Nat.add_mod,Nat.mul_mod,eq.2,eq.1];simp
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
theorem unit_00 (k : ℕ) : tariff (217548082+4831838208*k)=217548082+4831838208*k := by
  exact unit (RayPackedStock.called .of729_76 .of243_157 0 1 (by decide +kernel) (by decide +kernel) 45 1024 217548082 4831838208 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_00
theorem unit_01 (k : ℕ) : tariff (437068594+1019215872*k)=437068594+1019215872*k := by
  exact unit (RayPackedStock.from127 .of243_104 12 (by decide +kernel) 5269 12288 437068594 1019215872 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_01
theorem unit_02 (k : ℕ) : tariff (797778226+3057647616*k)=797778226+3057647616*k := by
  exact unit (RayPackedStock.interior .b4608_1202Path 2 (by decide +kernel) 797778226 3057647616 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_02
theorem unit_03 (k : ℕ) : tariff (4845318706+8153726976*k)=4845318706+8153726976*k := by
  exact unit (RayPackedStock.interior .b4608_2738Path 1 (by decide +kernel) 4845318706 8153726976 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_03
theorem unit_04 (k : ℕ) : tariff (6985313074+10871635968*k)=6985313074+10871635968*k := by
  exact unit (RayPackedStock.interior .b13824_8882Path 1 (by decide +kernel) 6985313074 10871635968 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_04
theorem unit_05 (k : ℕ) : tariff (7892904754+14693280768*k)=7892904754+14693280768*k := by
  exact WalletActualPolePrices.unit_237093 k
#print axioms unit_05
theorem unit_06 (k : ℕ) : tariff (10906688818+14495514624*k)=10906688818+14495514624*k := by
  exact unit (RayPackedStock.interior .b41472_31204Path 3 (by decide +kernel) 10906688818 14495514624 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_06
theorem unit_07 (k : ℕ) : tariff (23220527410+48922361856*k)=23220527410+48922361856*k := by
  exact unit (RayPackedStock.interior .b41472_19684Path 2 (by decide +kernel) 23220527410 48922361856 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_07
theorem unit_08 (k : ℕ) : tariff (31058500402+41278242816*k)=31058500402+41278242816*k := by
  exact unit (RayPackedStock.interior .b41472_31204Path 5 (by decide +kernel) 31058500402 41278242816 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_08
theorem unit_09 (k : ℕ) : tariff (66903107122+92876046336*k)=66903107122+92876046336*k := by
  apply WalletLastPivotRank.stock_floor (by omega)
  · unfold Row314OwnThreeFourFive.Raised;omega
  · exact inside .b41472_29874Path 4 (by decide +kernel) 66903107122 92876046336 (by decide +kernel) k
#print axioms unit_09
theorem unit_10 (k : ℕ) : tariff (78657073714+123834728448*k)=78657073714+123834728448*k := by
  exact unit (RayPackedStock.interior .b124416_79026Path 6 (by decide +kernel) 78657073714 123834728448 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_10
theorem unit_11 (k : ℕ) : tariff (84153549106+371504185344*k)=84153549106+371504185344*k := by
  exact unit (RayPackedStock.interior .b41472_9394Path 2 (by decide +kernel) 84153549106 371504185344 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_11
theorem unit_12 (k : ℕ) : tariff (97171160626+115964116992*k)=97171160626+115964116992*k := by
  exact unit (RayPackedStock.called .of729_76 .of243_212 15 29 (by decide +kernel) (by decide +kernel) 1715 2048 97171160626 115964116992 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_12
theorem unit_13 (k : ℕ) : tariff (103495057714+123834728448*k)=103495057714+123834728448*k := by
  exact unit (RayPackedStock.interior .b41472_34660Path 17 (by decide +kernel) 103495057714 123834728448 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_13
theorem unit_14 (k : ℕ) : tariff (112063036978+3710851743744*k)=112063036978+3710851743744*k := by
  exact unit (RayPackedStock.called .of729_76 .of729_325 15 0 (by decide +kernel) (by decide +kernel) 1978 65536 112063036978 3710851743744 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_14
theorem unit_15 (k : ℕ) : tariff (132637528882+165112971264*k)=132637528882+165112971264*k := by
  exact unit (RayPackedStock.from127 .of243_195 18 (by decide +kernel) 1599121 1990656 132637528882 165112971264 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_15
theorem unit_16 (k : ℕ) : tariff (141632897842+417942208512*k)=141632897842+417942208512*k := by
  apply WalletLastPivotRank.stock_floor (by omega)
  · unfold Row314OwnThreeFourFive.Raised;omega
  · exact inside .b124416_42162Path 4 (by decide +kernel) 141632897842 417942208512 (by decide +kernel) k
#print axioms unit_16
theorem unit_17 (k : ℕ) : tariff (395510881330+782757789696*k)=395510881330+782757789696*k := by
  exact unit (RayPackedStock.called .of729_256 .of81_28 2 0 (by decide +kernel) (by decide +kernel) 128 256 395510881330 782757789696 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_17
theorem unit_18 (k : ℕ) : tariff (395971280434+463856467968*k)=395971280434+463856467968*k := by
  exact unit (RayPackedStock.called .of729_76 .of81_25 15 0 (by decide +kernel) (by decide +kernel) 6992 8192 395971280434 463856467968 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_18
theorem unit_19 (k : ℕ) : tariff (785915642674+940369969152*k)=785915642674+940369969152*k := by
  apply WalletLastPivotRank.stock_floor (by omega)
  · unfold Row314OwnThreeFourFive.Raised;omega
  · exact inside .b41472_34660Path 12 (by decide +kernel) 785915642674 940369969152 (by decide +kernel) k
#print axioms unit_19
theorem unit_20 (k : ℕ) : tariff (880860761650+1043677052928*k)=880860761650+1043677052928*k := by
  exact unit (RayPackedStock.called .of243_123 .of243_22 5 0 (by decide +kernel) (by decide +kernel) 1727 2048 880860761650 1043677052928 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_20
theorem unit_21 (k : ℕ) : tariff (902068583986+927712935936*k)=902068583986+927712935936*k := by
  exact unit (RayPackedStock.called .of729_76 .of243_206 15 0 (by decide +kernel) (by decide +kernel) 15930 16384 902068583986 927712935936 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_21
theorem unit_22 (k : ℕ) : tariff (1459323000370+1761205026816*k)=1459323000370+1761205026816*k := by
  exact unit (RayPackedStock.interior .b124416_103090Path 14 (by decide +kernel) 1459323000370 1761205026816 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_22
theorem unit_23 (k : ℕ) : tariff (1549402361650+9393093476352*k)=1549402361650+9393093476352*k := by
  exact unit (RayPackedStock.called .of729_212 .of59049_9740 0 3 (by decide +kernel) (by decide +kernel) 82089 497664 1549402361650 9393093476352 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_23
theorem unit_24 (k : ℕ) : tariff (1622955612466+17832200896512*k)=1622955612466+17832200896512*k := by
  exact unit (RayPackedStock.called .of729_218 .of81_28 14 0 (by decide +kernel) (by decide +kernel) 22 256 1622955612466 17832200896512 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_24
theorem unit_25 (k : ℕ) : tariff (1670294914354+4458050224128*k)=1670294914354+4458050224128*k := by
  exact unit (RayPackedStock.interior .b41472_15538Path 6 (by decide +kernel) 1670294914354 4458050224128 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_25
theorem unit_26 (k : ℕ) : tariff (3139339460914+18786186952704*k)=3139339460914+18786186952704*k := by
  exact unit (RayPackedStock.called .of729_87 .of243_130 9 7 (by decide +kernel) (by decide +kernel) 170 1024 3139339460914 18786186952704 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_26
theorem unit_27 (k : ℕ) : tariff (3340589828914+8916100448256*k)=3340589828914+8916100448256*k := by
  exact unit (RayPackedStock.interior .b41472_15538Path 4 (by decide +kernel) 3340589828914 8916100448256 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_27
theorem unit_28 (k : ℕ) : tariff (4059795066418+4174708211712*k)=4059795066418+4174708211712*k := by
  exact unit (RayPackedStock.called .of243_123 .of81_25 5 0 (by decide +kernel) (by decide +kernel) 7965 8192 4059795066418 4174708211712 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_28
theorem unit_29 (k : ℕ) : tariff (5105807350066+142657607172096*k)=5105807350066+142657607172096*k := by
  exact unit (RayPackedStock.called .of729_218 .of243_22 14 0 (by decide +kernel) (by decide +kernel) 72 2048 5105807350066 142657607172096 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_29
theorem unit_30 (k : ℕ) : tariff (6001561677106+23776267862016*k)=6001561677106+23776267862016*k := by
  exact unit (RayPackedStock.interior .b41472_10468Path 10 (by decide +kernel) 6001561677106 23776267862016 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_30
theorem unit_31 (k : ℕ) : tariff (7150413910834+30091839012864*k)=7150413910834+30091839012864*k := by
  exact unit (RayPackedStock.from127 .of59049_14031 9 (by decide +kernel) 86207729 362797056 7150413910834 30091839012864 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_31
theorem unit_32 (k : ℕ) : tariff (7719832530226+15850845241344*k)=7719832530226+15850845241344*k := by
  exact unit (RayPackedStock.interior .b124416_60594Path 7 (by decide +kernel) 7719832530226 15850845241344 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_32
theorem unit_33 (k : ℕ) : tariff (8031402809650+71328803586048*k)=8031402809650+71328803586048*k := by
  exact unit (RayPackedStock.called .of729_218 .of6561_263 14 14 (by decide +kernel) (by decide +kernel) 114 1024 8031402809650 71328803586048 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_33
theorem unit_34 (k : ℕ) : tariff (10743117599026+31701690482688*k)=10743117599026+31701690482688*k := by
  exact unit (RayPackedStock.interior .b124416_42162Path 8 (by decide +kernel) 10743117599026 31701690482688 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_34
theorem unit_35 (k : ℕ) : tariff (13380848121394+47552535724032*k)=13380848121394+47552535724032*k := by
  exact unit (RayPackedStock.called .of729_13 .of81_64 1 0 (by decide +kernel) (by decide +kernel) 35 128 13380848121394 47552535724032 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_35
theorem unit_36 (k : ℕ) : tariff (23007496370482+253613523861504*k)=23007496370482+253613523861504*k := by
  exact unit (RayPackedStock.interior .b41472_3762Path 15 (by decide +kernel) 23007496370482 253613523861504 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_36
theorem unit_37 (k : ℕ) : tariff (28575026599474+71328803586048*k)=28575026599474+71328803586048*k := by
  exact unit (RayPackedStock.interior .b124416_49842Path 15 (by decide +kernel) 28575026599474 71328803586048 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_37
theorem unit_38 (k : ℕ) : tariff (221794696099378+380420285792256*k)=221794696099378+380420285792256*k := by
  exact unit (RayPackedStock.called .of729_13 .of2187_492 1 15 (by decide +kernel) (by decide +kernel) 596 1024 221794696099378 380420285792256 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_38
theorem unit_39 (k : ℕ) : tariff (236227848657202+285315214344192*k)=236227848657202+285315214344192*k := by
  exact unit (RayPackedStock.called .of729_218 .of729_329 14 3 (by decide +kernel) (by decide +kernel) 3390 4096 236227848657202 285315214344192 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_39
theorem unit_40 (k : ℕ) : tariff (301426833185074+570630428688384*k)=301426833185074+570630428688384*k := by
  exact unit (RayPackedStock.called .of729_218 .of2187_1721 14 16 (by decide +kernel) (by decide +kernel) 4326 8192 301426833185074 570630428688384 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_40
theorem unit_41 (k : ℕ) : tariff (791533729700146+1141260857376768*k)=791533729700146+1141260857376768*k := by
  exact unit (RayPackedStock.called .of729_218 .of243_147 14 0 (by decide +kernel) (by decide +kernel) 11362 16384 791533729700146 1141260857376768 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_41
theorem unit_42 (k : ℕ) : tariff (807136905484594+2282521714753536*k)=807136905484594+2282521714753536*k := by
  exact unit (RayPackedStock.called .of729_218 .of729_573 14 0 (by decide +kernel) (by decide +kernel) 11586 32768 807136905484594 2282521714753536 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_42
theorem unit_43 (k : ℕ) : tariff (1054349721819442+1141260857376768*k)=1054349721819442+1141260857376768*k := by
  exact unit (RayPackedStock.called .of729_218 .of729_606 14 0 (by decide +kernel) (by decide +kernel) 15135 16384 1054349721819442 1141260857376768 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_43
theorem unit_44 (k : ℕ) : tariff (1840438431643186+3043362286338048*k)=1840438431643186+3043362286338048*k := by
  exact unit (RayPackedStock.called .of729_13 .of81_69 1 0 (by decide +kernel) (by decide +kernel) 4953 8192 1840438431643186 3043362286338048 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_44
theorem unit_45 (k : ℕ) : tariff (2498372343887410+6086724572676096*k)=2498372343887410+6086724572676096*k := by
  exact unit (RayPackedStock.called .of729_13 .of243_55 1 0 (by decide +kernel) (by decide +kernel) 6724 16384 2498372343887410 6086724572676096 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_45
theorem unit_46 (k : ℕ) : tariff (3212533629540658+9130086859014144*k)=3212533629540658+9130086859014144*k := by
  exact unit (RayPackedStock.called .of729_218 .of6561_3297 14 22 (by decide +kernel) (by decide +kernel) 46118 131072 3212533629540658 9130086859014144 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_46
theorem unit_47 (k : ℕ) : tariff (7081619478476338+24346898290704384*k)=7081619478476338+24346898290704384*k := by
  exact unit (RayPackedStock.called .of729_13 .of6561_258 1 0 (by decide +kernel) (by decide +kernel) 19061 65536 7081619478476338 24346898290704384 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_47
theorem unit_48 (k : ℕ) : tariff (20368225404541234+36520347436056576*k)=20368225404541234+36520347436056576*k := by
  exact unit (RayPackedStock.called .of729_218 .of19683_10365 14 6 (by decide +kernel) (by decide +kernel) 292406 524288 20368225404541234 36520347436056576 (by decide +kernel) (by decide +kernel)) k
#print axioms unit_48
def charts : List (ℕ×ℕ) := [(217548082,4831838208),(437068594,1019215872),(797778226,3057647616),(4845318706,8153726976),(6985313074,10871635968),(7892904754,14693280768),(10906688818,14495514624),(23220527410,48922361856),(31058500402,41278242816),(66903107122,92876046336),(78657073714,123834728448),(84153549106,371504185344),(97171160626,115964116992),(103495057714,123834728448),(112063036978,3710851743744),(132637528882,165112971264),(141632897842,417942208512),(395510881330,782757789696),(395971280434,463856467968),(785915642674,940369969152),(880860761650,1043677052928),(902068583986,927712935936),(1459323000370,1761205026816),(1549402361650,9393093476352),(1622955612466,17832200896512),(1670294914354,4458050224128),(3139339460914,18786186952704),(3340589828914,8916100448256),(4059795066418,4174708211712),(5105807350066,142657607172096),(6001561677106,23776267862016),(7150413910834,30091839012864),(7719832530226,15850845241344),(8031402809650,71328803586048),(10743117599026,31701690482688),(13380848121394,47552535724032),(23007496370482,253613523861504),(28575026599474,71328803586048),(221794696099378,380420285792256),(236227848657202,285315214344192),(301426833185074,570630428688384),(791533729700146,1141260857376768),(807136905484594,2282521714753536),(1054349721819442,1141260857376768),(1840438431643186,3043362286338048),(2498372343887410,6086724572676096),(3212533629540658,9130086859014144),(7081619478476338,24346898290704384),(20368225404541234,36520347436056576)]
theorem certified {a s : ℕ} (entry : (a,s)∈charts) (k : ℕ) : tariff (a+s*k)=a+s*k := by
  simp only [charts,List.mem_cons,List.not_mem_nil,or_false] at entry
  rcases entry with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · cases h;exact unit_00 k
  · cases h;exact unit_01 k
  · cases h;exact unit_02 k
  · cases h;exact unit_03 k
  · cases h;exact unit_04 k
  · cases h;exact unit_05 k
  · cases h;exact unit_06 k
  · cases h;exact unit_07 k
  · cases h;exact unit_08 k
  · cases h;exact unit_09 k
  · cases h;exact unit_10 k
  · cases h;exact unit_11 k
  · cases h;exact unit_12 k
  · cases h;exact unit_13 k
  · cases h;exact unit_14 k
  · cases h;exact unit_15 k
  · cases h;exact unit_16 k
  · cases h;exact unit_17 k
  · cases h;exact unit_18 k
  · cases h;exact unit_19 k
  · cases h;exact unit_20 k
  · cases h;exact unit_21 k
  · cases h;exact unit_22 k
  · cases h;exact unit_23 k
  · cases h;exact unit_24 k
  · cases h;exact unit_25 k
  · cases h;exact unit_26 k
  · cases h;exact unit_27 k
  · cases h;exact unit_28 k
  · cases h;exact unit_29 k
  · cases h;exact unit_30 k
  · cases h;exact unit_31 k
  · cases h;exact unit_32 k
  · cases h;exact unit_33 k
  · cases h;exact unit_34 k
  · cases h;exact unit_35 k
  · cases h;exact unit_36 k
  · cases h;exact unit_37 k
  · cases h;exact unit_38 k
  · cases h;exact unit_39 k
  · cases h;exact unit_40 k
  · cases h;exact unit_41 k
  · cases h;exact unit_42 k
  · cases h;exact unit_43 k
  · cases h;exact unit_44 k
  · cases h;exact unit_45 k
  · cases h;exact unit_46 k
  · cases h;exact unit_47 k
  · cases h;exact unit_48 k
#print axioms certified
end CollatzConjecture.WalletPoleTerminalPrices
