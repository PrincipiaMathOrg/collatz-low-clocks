import Collatz.Community.Ledger.Row314RegisteredCarryWallet
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Exact30ComplementWallets
open Row314RegisteredCarryCharts (FootEntry UsedEntry)
open Row314Shared54Coupons (priced)
open Row314DirectAffineCoupons (stock)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private def foot_b243_172_0 : FootEntry :=
  ⟨⟨1913266,1119744⟩, Row314FootRank.b243_172[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_172, .b243_172, .of243_172, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_tickets729_45_0 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets729_45[0]'(by decide +kernel), ⟨Row314JointOwnOne.tickets729_45, .btickets729_45, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_89_10 : FootEntry :=
  ⟨⟨1530802,1119744⟩, Row314FootRank.b243_89[10]'(by decide +kernel),
    ⟨Row314FootRank.b243_89, .b243_89, .of243_89, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_515_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_515[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_515, .breplace729_515, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_14_10 : FootEntry :=
  ⟨⟨3424690,3359232⟩, Row314FootRank.b729_14[10]'(by decide +kernel),
    ⟨Row314FootRank.b729_14, .b729_14, .of729_14, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_298_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_298[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_298, .breplace729_298, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b2187_492_16 : FootEntry :=
  ⟨⟨12345778,10077696⟩, Row314FootRank.b2187_492[16]'(by decide +kernel),
    ⟨Row314FootRank.b2187_492, .b2187_492, .of2187_492, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_547_30 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_547[30]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_547, .breplace729_547, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_257_17 : FootEntry :=
  ⟨⟨4544434,3359232⟩, Row314FootRank.b729_257[17]'(by decide +kernel),
    ⟨Row314FootRank.b729_257, .b729_257, .of729_257, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_294_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_294[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_294, .breplace729_294, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_158_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_158[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_158, .breplace243_158, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b81_64_0 : FootEntry :=
  ⟨⟨669106,373248⟩, Row314FootRank.b81_64[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_64, .b81_64, .of81_64, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_714_1 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_714[1]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_714, .breplace729_714, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b2187_20_12 : FootEntry :=
  ⟨⟨10170802,10077696⟩, Row314FootRank.b2187_20[12]'(by decide +kernel),
    ⟨Row314FootRank.b2187_20, .b2187_20, .of2187_20, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_398_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_398[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_398, .breplace729_398, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_217_0 : FootEntry :=
  ⟨⟨2120626,1119744⟩, Row314FootRank.b243_217[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_217, .b243_217, .of243_217, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_46_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_46[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_46, .breplace729_46, List.getElem_mem (by decide +kernel)⟩⟩

theorem ray912 (k : ℕ) : stock (105796814482 + 130459631616 * k) = 2^30 * (105796814482 + 130459631616 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_172_0 unit_tickets729_45_0 (53145,65536) (196,243) (by decide +kernel) k

theorem ray913 (k : ℕ) : stock (20304658662706 + 158329674399744 * k) = (20304658662706 + 158329674399744 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨463762,419904⟩,Row314JointCheap.book729_76,.of729_76,Row314JointCheap.book729_76[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(4303117 + 33554432 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b27_13,.of27_13,Row314FootRank.b27_13[20]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (463762+419904*(4303117 + 33554432 * k)) % 19327352832 = 28780043986 % 19327352832
    omega
  · change (20304658662706 + 158329674399744 * k) = 5211442+4718592*(4303117 + 33554432 * k)
    omega


theorem ray914 (k : ℕ) : stock (5504034617650 + 39582418599936 * k) = (5504034617650 + 39582418599936 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(145806 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_269,.of729_269,Row314FootRank.b729_269[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(145806 + 1048576 * k)) % 603979776 = 827016850 % 603979776
    omega
  · change (5504034617650 + 39582418599936 * k) = 42416434+37748736*(145806 + 1048576 * k)
    omega


theorem ray915 (k : ℕ) : stock (15715319832133426 + 20266198323167232 * k) = (15715319832133426 + 20266198323167232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨796114,419904⟩,Row314JointCheap.book729_653,.of729_653,Row314JointCheap.book729_653[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(813111 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_218,.of729_218,Row314FootRank.b729_218[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (796114+419904*(813111 + 1048576 * k)) % 603979776 = 784763794 % 603979776
    omega
  · change (15715319832133426 + 20266198323167232 * k) = 36643553074+19327352832*(813111 + 1048576 * k)
    omega


theorem ray916 (k : ℕ) : stock (161633745638152498 + 162129586585337856 * k) = (161633745638152498 + 162129586585337856 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨5892562,3779136⟩,Row314JointCheap.book6561_3669,.of6561_3669,Row314JointCheap.book6561_3669[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(4181475 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_6131,.of6561_6131,Row314FootRank.b6561_6131[23]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (5892562+3779136*(4181475 + 4194304 * k)) % 2415919104 = 4673577106 % 2415919104
    omega
  · change (161633745638152498 + 162129586585337856 * k) = 60271778098+38654705664*(4181475 + 4194304 * k)
    omega


theorem ray917 (k : ℕ) : stock (351164514610 + 123834728448 * k) = (351164514610 + 123834728448 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_34660,.b41472_34660Path,Row314JointInterior.b41472_34660[17]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (351164514610 + 123834728448 * k) % 123834728448 = 351164514610 % 123834728448
  omega


theorem ray918 (k : ℕ) : stock (3784685266 + 30958682112 * k) = 2^30 * (3784685266 + 30958682112 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_89_10 unit_replace729_515_0 (249,2048) (28,243) (by decide +kernel) k

theorem ray919 (k : ℕ) : stock (11785179746098 + 19791209299968 * k) = (11785179746098 + 19791209299968 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(624400 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b59049_41366,.of59049_41366,Row314FootRank.b59049_41366[15]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(624400 + 1048576 * k)) % 1811939328 = 4893215122 % 1811939328
    omega
  · change (11785179746098 + 19791209299968 * k) = 24366898+18874368*(624400 + 1048576 * k)
    omega


theorem ray920 (k : ℕ) : stock (1498036884274 + 1855425871872 * k) = (1498036884274 + 1855425871872 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨237970,419904⟩,Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(52912 + 65536 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_1271,.of6561_1271,Row314FootRank.b6561_1271[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (237970+419904*(52912 + 65536 * k)) % 113246208 = 135187858 % 113246208
    omega
  · change (1498036884274 + 1855425871872 * k) = 16044850+28311552*(52912 + 65536 * k)
    omega


theorem ray921 (k : ℕ) : stock (38958166738 + 154618822656 * k) = 2^30 * (38958166738 + 154618822656 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_14_10 unit_replace729_298_0 (515,2048) (19,81) (by decide +kernel) k

theorem ray922 (k : ℕ) : stock (27142251821362 + 158329674399744 * k) = (27142251821362 + 158329674399744 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(719023 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_6374,.of6561_6374,Row314FootRank.b6561_6374[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(719023 + 4194304 * k)) % 2415919104 = 4763055826 % 2415919104
    omega
  · change (27142251821362 + 158329674399744 * k) = 42416434+37748736*(719023 + 4194304 * k)
    omega


theorem ray923 (k : ℕ) : stock (51142094290 + 231928233984 * k) = 2^30 * (51142094290 + 231928233984 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b2187_492_16 unit_replace729_547_30 (27,128) (160,729) (by decide +kernel) k

theorem ray924 (k : ℕ) : stock (1698356231218 + 2473901162496 * k) = (1698356231218 + 2473901162496 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨546706,419904⟩,Row314JointCheap.book729_220,.of729_220,Row314JointCheap.book729_220[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(179963 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_339,.of729_339,Row314FootRank.b729_339[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (546706+419904*(179963 + 262144 * k)) % 150994944 = 221253202 % 150994944
    omega
  · change (1698356231218 + 2473901162496 * k) = 12287026+9437184*(179963 + 262144 * k)
    omega


theorem ray925 (k : ℕ) : stock (9759860688178 + 19791209299968 * k) = (9759860688178 + 19791209299968 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨463762,419904⟩,Row314JointCheap.book729_76,.of729_76,Row314JointCheap.book729_76[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2068383 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b19683_9840,.of19683_9840,Row314FootRank.b19683_9840[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (463762+419904*(2068383 + 4194304 * k)) % 2415919104 = 3623719762 % 2415919104
    omega
  · change (9759860688178 + 19791209299968 * k) = 5211442+4718592*(2068383 + 4194304 * k)
    omega


theorem ray926 (k : ℕ) : stock (23038775474482 + 79164837199872 * k) = (23038775474482 + 79164837199872 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(610318 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_1021,.of6561_1021,Row314FootRank.b6561_1021[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(610318 + 2097152 * k)) % 1207959552 = 1395975826 % 1207959552
    omega
  · change (23038775474482 + 79164837199872 * k) = 42416434+37748736*(610318 + 2097152 * k)
    omega


theorem ray927 (k : ℕ) : stock (11432820964402 + 39582418599936 * k) = (11432820964402 + 39582418599936 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨546706,419904⟩,Row314JointCheap.book729_220,.of729_220,Row314JointCheap.book729_220[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1211464 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_409,.of729_409,Row314FootRank.b729_409[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (546706+419904*(1211464 + 4194304 * k)) % 2415919104 = 3772033426 % 2415919104
    omega
  · change (11432820964402 + 39582418599936 * k) = 12287026+9437184*(1211464 + 4194304 * k)
    omega


theorem ray928 (k : ℕ) : stock (16031441802034 + 29686813949952 * k) = (16031441802034 + 29686813949952 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨377938,419904⟩,Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(566250 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_491,.of729_491,Row314FootRank.b729_491[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (377938+419904*(566250 + 1048576 * k)) % 603979776 = 1010945746 % 603979776
    omega
  · change (16031441802034 + 29686813949952 * k) = 25482034+28311552*(566250 + 1048576 * k)
    omega


theorem ray929 (k : ℕ) : stock (14380741522 + 38654705664 * k) = 2^30 * (14380741522 + 38654705664 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_257_17 unit_replace729_294_0 (6094,16384) (89,243) (by decide +kernel) k

theorem ray930 (k : ℕ) : stock (2454219689266 + 12524124635136 * k) = (2454219689266 + 12524124635136 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨545554,419904⟩,Row314JointCheap.book729_218,.of729_218,Row314JointCheap.book729_218[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1604 + 8192 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b81_69,.of81_69,Row314FootRank.b81_69[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (545554+419904*(1604 + 8192 * k)) % 4718592 = 8750098 % 4718592
    omega
  · change (2454219689266 + 12524124635136 * k) = 1986301234+1528823808*(1604 + 8192 * k)
    omega


theorem ray931 (k : ℕ) : stock (379738902322 + 618475290624 * k) = (379738902322 + 618475290624 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(20118 + 32768 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_178,.of243_178,Row314FootRank.b243_178[2]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(20118 + 32768 * k)) % 169869312 = 294443794 % 169869312
    omega
  · change (379738902322 + 618475290624 * k) = 24366898+18874368*(20118 + 32768 * k)
    omega


theorem ray932 (k : ℕ) : stock (72290092690 + 130459631616 * k) = 2^30 * (72290092690 + 130459631616 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_172_0 unit_replace243_158_0 (36313,65536) (133,243) (by decide +kernel) k

theorem ray933 (k : ℕ) : stock (45064332946 + 43486543872 * k) = 2^30 * (45064332946 + 43486543872 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_64_0 unit_replace729_714_1 (67912,65536) (26,27) (by decide +kernel) k

theorem ray934 (k : ℕ) : stock (76080267154 + 173946175488 * k) = 2^30 * (76080267154 + 173946175488 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b2187_20_12 unit_replace729_398_0 (14331,32768) (955,2187) (by decide +kernel) k

theorem ray935 (k : ℕ) : stock (219111294610 + 260919263232 * k) = 2^30 * (219111294610 + 260919263232 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_217_0 unit_replace729_46_0 (110068,131072) (203,243) (by decide +kernel) k

end CollatzConjecture.Row314Exact30ComplementWallets
