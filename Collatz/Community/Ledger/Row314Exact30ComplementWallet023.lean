import Collatz.Community.Ledger.Row314RegisteredCarryWallet
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Exact30ComplementWallets
open Row314RegisteredCarryCharts (FootEntry UsedEntry)
open Row314Shared54Coupons (priced)
open Row314DirectAffineCoupons (stock)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private def foot_b729_257_18 : FootEntry :=
  ⟨⟨4544434,3359232⟩, Row314FootRank.b729_257[18]'(by decide +kernel),
    ⟨Row314FootRank.b729_257, .b729_257, .of729_257, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_tickets729_681_0 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets729_681[0]'(by decide +kernel), ⟨Row314JointOwnOne.tickets729_681, .btickets729_681, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_328_0 : FootEntry :=
  ⟨⟨4871602,3359232⟩, Row314FootRank.b729_328[0]'(by decide +kernel),
    ⟨Row314FootRank.b729_328, .b729_328, .of729_328, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_563_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_563[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_563, .breplace729_563, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b81_73_0 : FootEntry :=
  ⟨⟨710578,373248⟩, Row314FootRank.b81_73[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_73, .b81_73, .of81_73, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_289_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_289[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_289, .breplace729_289, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_205_18 : FootEntry :=
  ⟨⟨2065330,1119744⟩, Row314FootRank.b243_205[18]'(by decide +kernel),
    ⟨Row314FootRank.b243_205, .b243_205, .of243_205, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_148_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_148[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_148, .breplace243_148, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b6561_1476_2 : FootEntry :=
  ⟨⟨37035442,30233088⟩, Row314FootRank.b6561_1476[2]'(by decide +kernel),
    ⟨Row314FootRank.b6561_1476, .b6561_1476, .of6561_1476, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_558_12 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_558[12]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_558, .breplace729_558, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_491_12 : FootEntry :=
  ⟨⟨5622706,3359232⟩, Row314FootRank.b729_491[12]'(by decide +kernel),
    ⟨Row314FootRank.b729_491, .b729_491, .of729_491, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_655_17 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_655[17]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_655, .breplace729_655, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b19683_10629_7 : FootEntry :=
  ⟨⟨139678642,90699264⟩, Row314FootRank.b19683_10629[7]'(by decide +kernel),
    ⟨Row314FootRank.b19683_10629, .b19683_10629, .of19683_10629, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_547_30 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_547[30]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_547, .breplace729_547, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_677_9 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_677[9]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_677, .breplace729_677, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b81_64_0 : FootEntry :=
  ⟨⟨669106,373248⟩, Row314FootRank.b81_64[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_64, .b81_64, .of81_64, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_598_6 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_598[6]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_598, .breplace729_598, List.getElem_mem (by decide +kernel)⟩⟩

theorem ray552 (k : ℕ) : stock (52798266514 + 154618822656 * k) = 2^30 * (52798266514 + 154618822656 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_257_18 unit_tickets729_681_0 (2796,8192) (247,729) (by decide +kernel) k

theorem ray553 (k : ℕ) : stock (1071446459698 + 2473901162496 * k) = (1071446459698 + 2473901162496 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨463762,419904⟩,Row314JointCheap.book729_76,.of729_76,Row314JointCheap.book729_76[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(227068 + 524288 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_1596,.of2187_1596,Row314FootRank.b2187_1596[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (463762+419904*(227068 + 524288 * k)) % 301989888 = 522400402 % 301989888
    omega
  · change (1071446459698 + 2473901162496 * k) = 5211442+4718592*(227068 + 524288 * k)
    omega


theorem ray554 (k : ℕ) : stock (15630101074 + 38654705664 * k) = 2^30 * (15630101074 + 38654705664 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_328_0 unit_replace729_563_0 (3311,8192) (293,729) (by decide +kernel) k

theorem ray555 (k : ℕ) : stock (164060513938 + 173946175488 * k) = 2^30 * (164060513938 + 173946175488 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_73_0 unit_replace729_289_0 (247244,262144) (75,81) (by decide +kernel) k

theorem ray556 (k : ℕ) : stock (55939223314 + 231928233984 * k) = 2^30 * (55939223314 + 231928233984 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_205_18 unit_replace243_148_0 (1974,8192) (57,243) (by decide +kernel) k

theorem ray557 (k : ℕ) : stock (57715487506 + 86973087744 * k) = 2^30 * (57715487506 + 86973087744 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b6561_1476_2 unit_replace729_558_12 (5435,8192) (482,729) (by decide +kernel) k

theorem ray558 (k : ℕ) : stock (6037851538 + 6879707136 * k) = 2^30 * (6037851538 + 6879707136 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_491_12 unit_replace729_655_17 (223,256) (5,9) (by decide +kernel) k

theorem ray559 (k : ℕ) : stock (401414270114098 + 1266637395197952 * k) = (401414270114098 + 1266637395197952 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨14828626,11337408⟩,Row314JointCheap.book19683_6061,.of19683_6061,Row314JointCheap.book19683_6061[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(5191 + 16384 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_65,.of243_65,Row314FootRank.b243_65[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (14828626+11337408*(5191 + 16384 * k)) % 28311552 = 35908498 % 28311552
    omega
  · change (401414270114098 + 1266637395197952 * k) = 101115910450+77309411328*(5191 + 16384 * k)
    omega


theorem ray560 (k : ℕ) : stock (3161642554162 + 59373627899904 * k) = (3161642554162 + 59373627899904 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨517906,419904⟩,Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(111672 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_597,.of729_597,Row314FootRank.b729_597[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (517906+419904*(111672 + 2097152 * k)) % 1207959552 = 2197533970 % 1207959552
    omega
  · change (3161642554162 + 59373627899904 * k) = 34919218+28311552*(111672 + 2097152 * k)
    omega


theorem ray561 (k : ℕ) : stock (1489007402716978 + 1899956092796928 * k) = (1489007402716978 + 1899956092796928 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(13148408 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_78,.of243_78,Row314FootRank.b243_78[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(13148408 + 16777216 * k)) % 9663676416 = 12773761426 % 9663676416
    omega
  · change (1489007402716978 + 1899956092796928 * k) = 55480114+113246208*(13148408 + 16777216 * k)
    omega


theorem ray562 (k : ℕ) : stock (600598434610 + 1855425871872 * k) = (600598434610 + 1855425871872 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨377938,419904⟩,Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(21213 + 65536 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_480,.of729_480,Row314FootRank.b729_480[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (377938+419904*(21213 + 65536 * k)) % 113246208 = 187843474 % 113246208
    omega
  · change (600598434610 + 1855425871872 * k) = 25482034+28311552*(21213 + 65536 * k)
    omega


theorem ray563 (k : ℕ) : stock (1031913824050 + 463856467968 * k) = (1031913824050 + 463856467968 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_9316,.b41472_9316Path,Row314JointInterior.b41472_9316[3]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (1031913824050 + 463856467968 * k) % 463856467968 = 1031913824050 % 463856467968
  omega


theorem ray564 (k : ℕ) : stock (9040864688434 + 9895604649984 * k) = (9040864688434 + 9895604649984 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(239500 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_70,.of2187_70,Row314FootRank.b2187_70[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(239500 + 262144 * k)) % 150994944 = 155842066 % 150994944
    omega
  · change (9040864688434 + 9895604649984 * k) = 42416434+37748736*(239500 + 262144 * k)
    omega


theorem ray565 (k : ℕ) : stock (125189457202 + 154618822656 * k) = (125189457202 + 154618822656 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨463762,419904⟩,Row314JointCheap.book729_76,.of729_76,Row314JointCheap.book729_76[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(26530 + 32768 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_179,.of729_179,Row314FootRank.b729_179[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (463762+419904*(26530 + 32768 * k)) % 18874368 = 23514130 % 18874368
    omega
  · change (125189457202 + 154618822656 * k) = 5211442+4718592*(26530 + 32768 * k)
    omega


theorem ray566 (k : ℕ) : stock (96828261847858 + 158329674399744 * k) = (96828261847858 + 158329674399744 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨470098,419904⟩,Row314JointCheap.book729_87,.of729_87,Row314JointCheap.book729_87[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(320633 + 524288 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_201,.of243_201,Row314FootRank.b243_201[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (470098+419904*(320633 + 524288 * k)) % 301989888 = 552039058 % 301989888
    omega
  · change (96828261847858 + 158329674399744 * k) = 338088754+301989888*(320633 + 524288 * k)
    omega


theorem ray567 (k : ℕ) : stock (2765301387058 + 3710851743744 * k) = (2765301387058 + 3710851743744 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(24418 + 32768 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_179,.of729_179,Row314FootRank.b729_179[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(24418 + 32768 * k)) % 18874368 = 23514130 % 18874368
    omega
  · change (2765301387058 + 3710851743744 * k) = 55480114+113246208*(24418 + 32768 * k)
    omega


theorem ray568 (k : ℕ) : stock (7045345760050 + 7421703487488 * k) = (7045345760050 + 7421703487488 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨237970,419904⟩,Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(248850 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_70,.of2187_70,Row314FootRank.b2187_70[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (237970+419904*(248850 + 262144 * k)) % 150994944 = 155842066 % 150994944
    omega
  · change (7045345760050 + 7421703487488 * k) = 16044850+28311552*(248850 + 262144 * k)
    omega


theorem ray569 (k : ℕ) : stock (64411137266482 + 237494511599616 * k) = (64411137266482 + 237494511599616 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨517906,419904⟩,Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2275082 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b59049_53397,.of59049_53397,Row314FootRank.b59049_53397[17]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (517906+419904*(2275082 + 8388608 * k)) % 14495514624 = 27603614098 % 14495514624
    omega
  · change (64411137266482 + 237494511599616 * k) = 34919218+28311552*(2275082 + 8388608 * k)
    omega


theorem ray570 (k : ℕ) : stock (670284287794 + 3710851743744 * k) = (670284287794 + 3710851743744 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨345682,419904⟩,Row314JointCheap.book729_600,.of729_600,Row314JointCheap.book729_600[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(5918 + 32768 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_494,.of729_494,Row314FootRank.b729_494[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (345682+419904*(5918 + 32768 * k)) % 18874368 = 31669714 % 18874368
    omega
  · change (670284287794 + 3710851743744 * k) = 93228850+113246208*(5918 + 32768 * k)
    omega


theorem ray571 (k : ℕ) : stock (41441523830578 + 237494511599616 * k) = (41441523830578 + 237494511599616 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨345682,419904⟩,Row314JointCheap.book729_600,.of729_600,Row314JointCheap.book729_600[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(365941 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_293,.of729_293,Row314FootRank.b729_293[13]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (345682+419904*(365941 + 2097152 * k)) % 3623878656 = 5081410450 % 3623878656
    omega
  · change (41441523830578 + 237494511599616 * k) = 93228850+113246208*(365941 + 2097152 * k)
    omega


theorem ray572 (k : ℕ) : stock (127488074770 + 154618822656 * k) = 2^30 * (127488074770 + 154618822656 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b19683_10629_7 unit_replace729_547_30 (104,128) (5409,6561) (by decide +kernel) k

theorem ray573 (k : ℕ) : stock (1652258621746 + 695784701952 * k) = (1652258621746 + 695784701952 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_15538,.b41472_15538Path,Row314JointInterior.b41472_15538[9]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (1652258621746 + 695784701952 * k) % 695784701952 = 1652258621746 % 695784701952
  omega


theorem ray574 (k : ℕ) : stock (31062132370 + 86973087744 * k) = 2^30 * (31062132370 + 86973087744 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_73_0 unit_replace729_677_9 (46810,131072) (27,81) (by decide +kernel) k

theorem ray575 (k : ℕ) : stock (44904416914 + 86973087744 * k) = 2^30 * (44904416914 + 86973087744 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_64_0 unit_replace729_598_6 (67671,131072) (40,81) (by decide +kernel) k

end CollatzConjecture.Row314Exact30ComplementWallets
