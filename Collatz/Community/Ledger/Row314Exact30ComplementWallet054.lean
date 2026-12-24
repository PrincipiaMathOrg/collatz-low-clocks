import Collatz.Community.Ledger.Row314RegisteredCarryWallet
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Exact30ComplementWallets
open Row314RegisteredCarryCharts (FootEntry UsedEntry)
open Row314Shared54Coupons (priced)
open Row314DirectAffineCoupons (stock)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private def foot_b729_314_7 : FootEntry :=
  ⟨⟨4807090,3359232⟩, Row314FootRank.b729_314[7]'(by decide +kernel),
    ⟨Row314FootRank.b729_314, .b729_314, .of729_314, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_117_6 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_117[6]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_117, .breplace243_117, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_723_0 : FootEntry :=
  ⟨⟨6691762,3359232⟩, Row314FootRank.b729_723[0]'(by decide +kernel),
    ⟨Row314FootRank.b729_723, .b729_723, .of729_723, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_515_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_515[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_515, .breplace729_515, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_573_0 : FootEntry :=
  ⟨⟨6000562,3359232⟩, Row314FootRank.b729_573[0]'(by decide +kernel),
    ⟨Row314FootRank.b729_573, .b729_573, .of729_573, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_70_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_70[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_70, .breplace729_70, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_227_0 : FootEntry :=
  ⟨⟨2166706,1119744⟩, Row314FootRank.b243_227[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_227, .b243_227, .of243_227, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_257_17 : FootEntry :=
  ⟨⟨4544434,3359232⟩, Row314FootRank.b729_257[17]'(by decide +kernel),
    ⟨Row314FootRank.b729_257, .b729_257, .of729_257, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_262_14 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_262[14]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_262, .breplace729_262, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_217_0 : FootEntry :=
  ⟨⟨2120626,1119744⟩, Row314FootRank.b243_217[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_217, .b243_217, .of243_217, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_495_6 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_495[6]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_495, .breplace729_495, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b6561_258_0 : FootEntry :=
  ⟨⟨31422898,30233088⟩, Row314FootRank.b6561_258[0]'(by decide +kernel),
    ⟨Row314FootRank.b6561_258, .b6561_258, .of6561_258, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_382_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_382[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_382, .breplace729_382, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_34_8 : FootEntry :=
  ⟨⟨3516850,3359232⟩, Row314FootRank.b729_34[8]'(by decide +kernel),
    ⟨Row314FootRank.b729_34, .b729_34, .of729_34, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_tickets243_229_0 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets243_229[0]'(by decide +kernel), ⟨Row314JointOwnOne.tickets243_229, .btickets243_229, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_437_0 : FootEntry :=
  ⟨⟨5373874,3359232⟩, Row314FootRank.b729_437[0]'(by decide +kernel),
    ⟨Row314FootRank.b729_437, .b729_437, .of729_437, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_81_43 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_81[43]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_81, .breplace243_81, List.getElem_mem (by decide +kernel)⟩⟩

theorem ray1296 (k : ℕ) : stock (184687841746 + 195689447424 * k) = 2^30 * (184687841746 + 195689447424 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_314_7 unit_replace243_117_6 (965,1024) (24,27) (by decide +kernel) k

theorem ray1297 (k : ℕ) : stock (503046263602 + 927712935936 * k) = (503046263602 + 927712935936 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨517906,419904⟩,Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(17767 + 32768 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_646,.of2187_646,Row314FootRank.b2187_646[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (517906+419904*(17767 + 32768 * k)) % 18874368 = 24451282 % 18874368
    omega
  · change (503046263602 + 927712935936 * k) = 34919218+28311552*(17767 + 32768 * k)
    omega


theorem ray1298 (k : ℕ) : stock (1321272313138 + 4947802324992 * k) = (1321272313138 + 4947802324992 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨463762,419904⟩,Row314JointCheap.book729_76,.of729_76,Row314JointCheap.book729_76[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(280013 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_491,.of729_491,Row314FootRank.b729_491[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (463762+419904*(280013 + 1048576 * k)) % 603979776 = 1010945746 % 603979776
    omega
  · change (1321272313138 + 4947802324992 * k) = 5211442+4718592*(280013 + 1048576 * k)
    omega


theorem ray1299 (k : ℕ) : stock (5752702598194 + 19791209299968 * k) = (5752702598194 + 19791209299968 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨546706,419904⟩,Row314JointCheap.book729_220,.of729_220,Row314JointCheap.book729_220[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(609577 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_1964,.of2187_1964,Row314FootRank.b2187_1964[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (546706+419904*(609577 + 2097152 * k)) % 1207959552 = 2292861394 % 1207959552
    omega
  · change (5752702598194 + 19791209299968 * k) = 12287026+9437184*(609577 + 2097152 * k)
    omega


theorem ray1300 (k : ℕ) : stock (28283378073912370 + 40532396646334464 * k) = (28283378073912370 + 40532396646334464 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨210898,139968⟩,Row314JointCheap.book243_123,.of243_123,Row314JointCheap.book243_123[14]'(by decide +kernel), List.getElem_mem (by decide +kernel),(365845 + 524288 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_137,.of243_137,Row314FootRank.b243_137[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (210898+139968*(365845 + 524288 * k)) % 301989888 = 472502674 % 301989888
    omega
  · change (28283378073912370 + 40532396646334464 * k) = 116486620210+77309411328*(365845 + 524288 * k)
    omega


theorem ray1301 (k : ℕ) : stock (116764294680370 + 474989023199232 * k) = (116764294680370 + 474989023199232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨345682,419904⟩,Row314JointCheap.book729_600,.of729_600,Row314JointCheap.book729_600[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1031065 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_536,.of729_536,Row314FootRank.b729_536[23]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (345682+419904*(1031065 + 4194304 * k)) % 7247757312 = 12578739346 % 7247757312
    omega
  · change (116764294680370 + 474989023199232 * k) = 93228850+113246208*(1031065 + 4194304 * k)
    omega


theorem ray1302 (k : ℕ) : stock (143708537746 + 231928233984 * k) = 2^30 * (143708537746 + 231928233984 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_723_0 unit_replace729_515_0 (1267,2048) (450,729) (by decide +kernel) k

theorem ray1303 (k : ℕ) : stock (1682171460658 + 4947802324992 * k) = (1682171460658 + 4947802324992 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨546706,419904⟩,Row314JointCheap.book729_220,.of729_220,Row314JointCheap.book729_220[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(178248 + 524288 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_618,.of729_618,Row314FootRank.b729_618[8]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (546706+419904*(178248 + 524288 * k)) % 301989888 = 558082450 % 301989888
    omega
  · change (1682171460658 + 4947802324992 * k) = 12287026+9437184*(178248 + 524288 * k)
    omega


theorem ray1304 (k : ℕ) : stock (92706861970 + 154618822656 * k) = 2^30 * (92706861970 + 154618822656 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_573_0 unit_replace729_70_0 (4910,8192) (436,729) (by decide +kernel) k

theorem ray1305 (k : ℕ) : stock (183343770514 + 231928233984 * k) = 2^30 * (183343770514 + 231928233984 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_227_0 unit_replace729_70_0 (6474,8192) (191,243) (by decide +kernel) k

theorem ray1306 (k : ℕ) : stock (10469028754 + 154618822656 * k) = 2^30 * (10469028754 + 154618822656 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_257_17 unit_replace729_262_14 (4436,65536) (47,729) (by decide +kernel) k

theorem ray1307 (k : ℕ) : stock (401083975655218 + 949978046398464 * k) = (401083975655218 + 949978046398464 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨458578,419904⟩,Row314JointCheap.book729_67,.of729_67,Row314JointCheap.book729_67[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(110677 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_573,.of729_573,Row314FootRank.b729_573[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (458578+419904*(110677 + 262144 * k)) % 150994944 = 269720722 % 150994944
    omega
  · change (401083975655218 + 949978046398464 * k) = 3957645106+3623878656*(110677 + 262144 * k)
    omega


theorem ray1308 (k : ℕ) : stock (3385726548274 + 39582418599936 * k) = (3385726548274 + 39582418599936 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(89690 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_778,.of2187_778,Row314FootRank.b2187_778[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(89690 + 1048576 * k)) % 603979776 = 818895250 % 603979776
    omega
  · change (3385726548274 + 39582418599936 * k) = 42416434+37748736*(89690 + 1048576 * k)
    omega


theorem ray1309 (k : ℕ) : stock (28603524754 + 32614907904 * k) = 2^30 * (28603524754 + 32614907904 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_217_0 unit_replace729_495_6 (14367,16384) (22,27) (by decide +kernel) k

theorem ray1310 (k : ℕ) : stock (7189509841714 + 9895604649984 * k) = (7189509841714 + 9895604649984 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1523654 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b81_52,.of81_52,Row314FootRank.b81_52[3]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(1523654 + 2097152 * k)) % 1207959552 = 1986501394 % 1207959552
    omega
  · change (7189509841714 + 9895604649984 * k) = 8266546+4718592*(1523654 + 2097152 * k)
    omega


theorem ray1311 (k : ℕ) : stock (5834133316362034 + 60798594969501696 * k) = (5834133316362034 + 60798594969501696 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨458578,419904⟩,Row314JointCheap.book729_67,.of729_67,Row314JointCheap.book729_67[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1609913 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_695,.of729_695,Row314FootRank.b729_695[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (458578+419904*(1609913 + 16777216 * k)) % 9663676416 = 18879370642 % 9663676416
    omega
  · change (5834133316362034 + 60798594969501696 * k) = 3957645106+3623878656*(1609913 + 16777216 * k)
    omega


theorem ray1312 (k : ℕ) : stock (36831634303265074 + 81064793292668928 * k) = (36831634303265074 + 81064793292668928 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨210898,139968⟩,Row314JointCheap.book243_123,.of243_123,Row314JointCheap.book243_123[17]'(by decide +kernel), List.getElem_mem (by decide +kernel),(476417 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_889,.of2187_889,Row314FootRank.b2187_889[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (210898+139968*(476417 + 1048576 * k)) % 603979776 = 849549970 % 603979776
    omega
  · change (36831634303265074 + 81064793292668928 * k) = 116486613298+77309411328*(476417 + 1048576 * k)
    omega


theorem ray1313 (k : ℕ) : stock (1648754442570034 + 2533274790395904 * k) = (1648754442570034 + 2533274790395904 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨546706,419904⟩,Row314JointCheap.book729_220,.of729_220,Row314JointCheap.book729_220[3]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2729816 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_112,.of243_112,Row314FootRank.b243_112[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (546706+419904*(2729816 + 4194304 * k)) % 2415919104 = 3531468178 % 2415919104
    omega
  · change (1648754442570034 + 2533274790395904 * k) = 786368818+603979776*(2729816 + 4194304 * k)
    omega


theorem ray1314 (k : ℕ) : stock (50433796882 + 77309411328 * k) = 2^30 * (50433796882 + 77309411328 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b6561_258_0 unit_replace729_382_0 (1335,2048) (157,243) (by decide +kernel) k

theorem ray1315 (k : ℕ) : stock (230476166866 + 260919263232 * k) = 2^30 * (230476166866 + 260919263232 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_34_8 unit_tickets243_229_0 (1808,2048) (642,729) (by decide +kernel) k

theorem ray1316 (k : ℕ) : stock (104749899922 + 173946175488 * k) = 2^30 * (104749899922 + 173946175488 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_437_0 unit_replace243_81_43 (2465,4096) (145,243) (by decide +kernel) k

theorem ray1317 (k : ℕ) : stock (10499842361447218 + 20266198323167232 * k) = (10499842361447218 + 20266198323167232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨470098,419904⟩,Row314JointCheap.book729_87,.of729_87,Row314JointCheap.book729_87[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(34768853 + 67108864 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_654,.of729_654,Row314FootRank.b729_654[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (470098+419904*(34768853 + 67108864 * k)) % 115964116992 = 220030413202 % 115964116992
    omega
  · change (10499842361447218 + 20266198323167232 * k) = 338088754+301989888*(34768853 + 67108864 * k)
    omega


theorem ray1318 (k : ℕ) : stock (887284095160114 + 949978046398464 * k) = (887284095160114 + 949978046398464 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(7835000 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_5836,.of6561_5836,Row314FootRank.b6561_5836[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(7835000 + 8388608 * k)) % 4831838208 = 9129902482 % 4831838208
    omega
  · change (887284095160114 + 949978046398464 * k) = 55480114+113246208*(7835000 + 8388608 * k)
    omega


theorem ray1319 (k : ℕ) : stock (4307669189938 + 4947802324992 * k) = (4307669189938 + 4947802324992 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨463762,419904⟩,Row314JointCheap.book729_76,.of729_76,Row314JointCheap.book729_76[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(912913 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_409,.of729_409,Row314FootRank.b729_409[7]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (463762+419904*(912913 + 1048576 * k)) % 1811939328 = 2829025234 % 1811939328
    omega
  · change (4307669189938 + 4947802324992 * k) = 5211442+4718592*(912913 + 1048576 * k)
    omega


end CollatzConjecture.Row314Exact30ComplementWallets
