import Collatz.Community.Ledger.Row314RegisteredCarryWallet
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Exact30ComplementWallets
open Row314RegisteredCarryCharts (FootEntry UsedEntry)
open Row314Shared54Coupons (priced)
open Row314DirectAffineCoupons (stock)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private def foot_b81_73_0 : FootEntry :=
  ⟨⟨710578,373248⟩, Row314FootRank.b81_73[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_73, .b81_73, .of81_73, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_tickets729_45_1 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets729_45[1]'(by decide +kernel), ⟨Row314JointOwnOne.tickets729_45, .btickets729_45, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b6561_1476_2 : FootEntry :=
  ⟨⟨37035442,30233088⟩, Row314FootRank.b6561_1476[2]'(by decide +kernel),
    ⟨Row314FootRank.b6561_1476, .b6561_1476, .of6561_1476, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_710_19 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_710[19]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_710, .breplace729_710, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_217_0 : FootEntry :=
  ⟨⟨2120626,1119744⟩, Row314FootRank.b243_217[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_217, .b243_217, .of243_217, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_0_16 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_0[16]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_0, .breplace243_0, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_539_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_539[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_539, .breplace729_539, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_25_12 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_25[12]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_25, .breplace243_25, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_494_0 : FootEntry :=
  ⟨⟨5636530,3359232⟩, Row314FootRank.b729_494[0]'(by decide +kernel),
    ⟨Row314FootRank.b729_494, .b729_494, .of729_494, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_tickets81_37_0 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets81_37[0]'(by decide +kernel), ⟨Row314JointOwnOne.tickets81_37, .btickets81_37, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_212_21 : FootEntry :=
  ⟨⟨2097586,1119744⟩, Row314FootRank.b243_212[21]'(by decide +kernel),
    ⟨Row314FootRank.b243_212, .b243_212, .of243_212, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_65_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_65[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_65, .breplace729_65, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b27_13_17 : FootEntry :=
  ⟨⟨185266,124416⟩, Row314FootRank.b27_13[17]'(by decide +kernel),
    ⟨Row314FootRank.b27_13, .b27_13, .of27_13, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_515_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_515[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_515, .breplace729_515, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_629_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_629[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_629, .breplace729_629, List.getElem_mem (by decide +kernel)⟩⟩

theorem ray384 (k : ℕ) : stock (110205487862578 + 118747255799808 * k) = (110205487862578 + 118747255799808 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨377938,419904⟩,Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(3892597 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_409,.of729_409,Row314FootRank.b729_409[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (377938+419904*(3892597 + 4194304 * k)) % 2415919104 = 3772033426 % 2415919104
    omega
  · change (110205487862578 + 118747255799808 * k) = 25482034+28311552*(3892597 + 4194304 * k)
    omega


theorem ray385 (k : ℕ) : stock (47301471866674 + 474989023199232 * k) = (47301471866674 + 474989023199232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨495442,419904⟩,Row314JointCheap.book729_131,.of729_131,Row314JointCheap.book729_131[3]'(by decide +kernel), List.getElem_mem (by decide +kernel),(3262 + 32768 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_435,.of729_435,Row314FootRank.b729_435[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (495442+419904*(3262 + 32768 * k)) % 18874368 = 30142162 % 18874368
    omega
  · change (47301471866674 + 474989023199232 * k) = 17103163186+14495514624*(3262 + 32768 * k)
    omega


theorem ray386 (k : ℕ) : stock (51739076242 + 86973087744 * k) = 2^30 * (51739076242 + 86973087744 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_73_0 unit_tickets729_45_1 (77971,131072) (15,27) (by decide +kernel) k

theorem ray387 (k : ℕ) : stock (252026623984690 + 2849934139195392 * k) = (252026623984690 + 2849934139195392 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨447634,419904⟩,Row314JointCheap.book729_48,.of729_48,Row314JointCheap.book729_48[5]'(by decide +kernel), List.getElem_mem (by decide +kernel),(46363 + 524288 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b27_13,.of27_13,Row314FootRank.b27_13[7]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (447634+419904*(46363 + 524288 * k)) % 905969664 = 1349063506 % 905969664
    omega
  · change (252026623984690 + 2849934139195392 * k) = 5794792498+5435817984*(46363 + 524288 * k)
    omega


theorem ray388 (k : ℕ) : stock (10132087099186 + 19791209299968 * k) = (10132087099186 + 19791209299968 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(536816 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_51,.of243_51,Row314FootRank.b243_51[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(536816 + 1048576 * k)) % 603979776 = 731251090 % 603979776
    omega
  · change (10132087099186 + 19791209299968 * k) = 24366898+18874368*(536816 + 1048576 * k)
    omega


theorem ray389 (k : ℕ) : stock (5427589906 + 21743271936 * k) = 2^30 * (5427589906 + 21743271936 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b6561_1476_2 unit_replace729_710_19 (510,2048) (180,729) (by decide +kernel) k

theorem ray390 (k : ℕ) : stock (45098100370 + 130459631616 * k) = 2^30 * (45098100370 + 130459631616 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_217_0 unit_replace243_0_16 (22653,65536) (26,81) (by decide +kernel) k

theorem ray391 (k : ℕ) : stock (192993887890 + 260919263232 * k) = 2^30 * (192993887890 + 260919263232 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_217_0 unit_replace729_539_0 (96948,131072) (179,243) (by decide +kernel) k

theorem ray392 (k : ℕ) : stock (52206216850 + 173946175488 * k) = 2^30 * (52206216850 + 173946175488 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_73_0 unit_replace243_25_12 (78675,262144) (7,27) (by decide +kernel) k

theorem ray393 (k : ℕ) : stock (75661262290 + 77309411328 * k) = 2^30 * (75661262290 + 77309411328 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_494_0 unit_tickets81_37_0 (4007,4096) (712,729) (by decide +kernel) k

theorem ray394 (k : ℕ) : stock (2035227769138 + 2473901162496 * k) = (2035227769138 + 2473901162496 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(53914 + 65536 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_178,.of243_178,Row314FootRank.b243_178[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(53914 + 65536 * k)) % 37748736 = 65431954 % 37748736
    omega
  · change (2035227769138 + 2473901162496 * k) = 42416434+37748736*(53914 + 65536 * k)
    omega


theorem ray395 (k : ℕ) : stock (4107539828530 + 19791209299968 * k) = (4107539828530 + 19791209299968 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(217624 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_218,.of729_218,Row314FootRank.b729_218[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(217624 + 1048576 * k)) % 603979776 = 784763794 % 603979776
    omega
  · change (4107539828530 + 19791209299968 * k) = 24366898+18874368*(217624 + 1048576 * k)
    omega


theorem ray396 (k : ℕ) : stock (10010215305010 + 19791209299968 * k) = (10010215305010 + 19791209299968 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(530359 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_1578,.of2187_1578,Row314FootRank.b2187_1578[2]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(530359 + 1048576 * k)) % 603979776 = 1039829842 % 603979776
    omega
  · change (10010215305010 + 19791209299968 * k) = 24366898+18874368*(530359 + 1048576 * k)
    omega


theorem ray397 (k : ℕ) : stock (1480387474 + 12230590464 * k) = 2^30 * (1480387474 + 12230590464 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_212_21 unit_replace729_65_0 (2,32) (0,9) (by decide +kernel) k

theorem ray398 (k : ℕ) : stock (794343822130 + 1855425871872 * k) = (794343822130 + 1855425871872 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨517906,419904⟩,Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(28056 + 65536 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_72,.of729_72,Row314FootRank.b729_72[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (517906+419904*(28056 + 65536 * k)) % 37748736 = 41487634 % 37748736
    omega
  · change (794343822130 + 1855425871872 * k) = 34919218+28311552*(28056 + 65536 * k)
    omega


theorem ray399 (k : ℕ) : stock (1488249128242 + 2473901162496 * k) = (1488249128242 + 2473901162496 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨463762,419904⟩,Row314JointCheap.book729_76,.of729_76,Row314JointCheap.book729_76[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(315400 + 524288 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_402,.of729_402,Row314FootRank.b729_402[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (463762+419904*(315400 + 524288 * k)) % 301989888 = 468604306 % 301989888
    omega
  · change (1488249128242 + 2473901162496 * k) = 5211442+4718592*(315400 + 524288 * k)
    omega


theorem ray400 (k : ℕ) : stock (245388164914 + 3131031158784 * k) = (245388164914 + 3131031158784 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨526546,419904⟩,Row314JointCheap.book729_185,.of729_185,Row314JointCheap.book729_185[11]'(by decide +kernel), List.getElem_mem (by decide +kernel),(0 + 16 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (526546+419904*(0 + 16 * k)) % 82944 = 111826 % 82944
    omega
  · change (245388164914 + 3131031158784 * k) = 245388164914+195689447424*(0 + 16 * k)
    omega


theorem ray401 (k : ℕ) : stock (17630487385002802 + 20266198323167232 * k) = (17630487385002802 + 20266198323167232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨22502098,11337408⟩,Row314JointCheap.book19683_19383,.of19683_19383,Row314JointCheap.book19683_19383[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(228049 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_33,.of243_33,Row314FootRank.b243_33[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (22502098+11337408*(228049 + 262144 * k)) % 150994944 = 171627922 % 150994944
    omega
  · change (17630487385002802 + 20266198323167232 * k) = 153441063730+77309411328*(228049 + 262144 * k)
    omega


theorem ray402 (k : ℕ) : stock (5452463526706 + 9895604649984 * k) = (5452463526706 + 9895604649984 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨470098,419904⟩,Row314JointCheap.book729_87,.of729_87,Row314JointCheap.book729_87[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(18054 + 32768 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_494,.of729_494,Row314FootRank.b729_494[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (470098+419904*(18054 + 32768 * k)) % 18874368 = 31669714 % 18874368
    omega
  · change (5452463526706 + 9895604649984 * k) = 338088754+301989888*(18054 + 32768 * k)
    omega


theorem ray403 (k : ℕ) : stock (151801010491186 + 949978046398464 * k) = (151801010491186 + 949978046398464 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨485650,419904⟩,Row314JointCheap.book729_114,.of729_114,Row314JointCheap.book729_114[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1340450 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_357,.of729_357,Row314FootRank.b729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (485650+419904*(1340450 + 8388608 * k)) % 4831838208 = 7199408530 % 4831838208
    omega
  · change (151801010491186 + 949978046398464 * k) = 130977586+113246208*(1340450 + 8388608 * k)
    omega


theorem ray404 (k : ℕ) : stock (139843983826 + 173946175488 * k) = 2^30 * (139843983826 + 173946175488 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b27_13_17 unit_replace729_515_0 (1645,2048) (20,27) (by decide +kernel) k

theorem ray405 (k : ℕ) : stock (5709256445746 + 9895604649984 * k) = (5709256445746 + 9895604649984 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(302486 + 524288 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_434,.of729_434,Row314FootRank.b729_434[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(302486 + 524288 * k)) % 301989888 = 481860370 % 301989888
    omega
  · change (5709256445746 + 9895604649984 * k) = 24366898+18874368*(302486 + 524288 * k)
    omega


theorem ray406 (k : ℕ) : stock (94195123858 + 173946175488 * k) = 2^30 * (94195123858 + 173946175488 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_73_0 unit_replace729_629_0 (141954,262144) (42,81) (by decide +kernel) k

theorem ray407 (k : ℕ) : stock (74253607427890 + 15199648742375424 * k) = (74253607427890 + 15199648742375424 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨458578,419904⟩,Row314JointCheap.book729_67,.of729_67,Row314JointCheap.book729_67[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(20489 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_409,.of729_409,Row314FootRank.b729_409[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (458578+419904*(20489 + 4194304 * k)) % 2415919104 = 3772033426 % 2415919104
    omega
  · change (74253607427890 + 15199648742375424 * k) = 3957645106+3623878656*(20489 + 4194304 * k)
    omega


end CollatzConjecture.Row314Exact30ComplementWallets
