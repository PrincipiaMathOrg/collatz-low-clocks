import Collatz.Community.Ledger.Row314RegisteredCarryWallet
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Exact30ComplementWallets
open Row314RegisteredCarryCharts (FootEntry UsedEntry)
open Row314Shared54Coupons (priced)
open Row314DirectAffineCoupons (stock)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private def foot_b81_42_23 : FootEntry :=
  ⟨⟨567730,373248⟩, Row314FootRank.b81_42[23]'(by decide +kernel),
    ⟨Row314FootRank.b81_42, .b81_42, .of81_42, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_236_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_236[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_236, .breplace243_236, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_205_18 : FootEntry :=
  ⟨⟨2065330,1119744⟩, Row314FootRank.b243_205[18]'(by decide +kernel),
    ⟨Row314FootRank.b243_205, .b243_205, .of243_205, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_627_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_627[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_627, .breplace729_627, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b81_69_0 : FootEntry :=
  ⟨⟨692146,373248⟩, Row314FootRank.b81_69[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_69, .b81_69, .of81_69, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_577_11 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_577[11]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_577, .breplace729_577, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_184_12 : FootEntry :=
  ⟨⟨1968562,1119744⟩, Row314FootRank.b243_184[12]'(by decide +kernel),
    ⟨Row314FootRank.b243_184, .b243_184, .of243_184, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace81_20_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace81_20[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace81_20, .breplace81_20, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_189_18 : FootEntry :=
  ⟨⟨1991602,1119744⟩, Row314FootRank.b243_189[18]'(by decide +kernel),
    ⟨Row314FootRank.b243_189, .b243_189, .of243_189, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_70_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_70[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_70, .breplace729_70, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_172_0 : FootEntry :=
  ⟨⟨1913266,1119744⟩, Row314FootRank.b243_172[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_172, .b243_172, .of243_172, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_tickets729_450_0 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets729_450[0]'(by decide +kernel), ⟨Row314JointOwnOne.tickets729_450, .btickets729_450, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_257_18 : FootEntry :=
  ⟨⟨4544434,3359232⟩, Row314FootRank.b729_257[18]'(by decide +kernel),
    ⟨Row314FootRank.b729_257, .b729_257, .of729_257, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_172_3 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_172[3]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_172, .breplace729_172, List.getElem_mem (by decide +kernel)⟩⟩

theorem ray24 (k : ℕ) : stock (693177009202 + 4174708211712 * k) = (693177009202 + 4174708211712 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨210898,139968⟩,Row314JointCheap.book243_123,.of243_123,Row314JointCheap.book243_123[13]'(by decide +kernel), List.getElem_mem (by decide +kernel),(41 + 256 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (210898+139968*(41 + 256 * k)) % 147456 = 198802 % 147456
    omega
  · change (693177009202 + 4174708211712 * k) = 24571397170+16307453952*(41 + 256 * k)
    omega


theorem ray25 (k : ℕ) : stock (23331158866 + 65229815808 * k) = 2^30 * (23331158866 + 65229815808 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_42_23 unit_replace243_236_0 (731,2048) (27,81) (by decide +kernel) k

theorem ray26 (k : ℕ) : stock (21696578866 + 154618822656 * k) = (21696578866 + 154618822656 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨463762,419904⟩,Row314JointCheap.book729_76,.of729_76,Row314JointCheap.book729_76[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(4597 + 32768 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_646,.of2187_646,Row314FootRank.b2187_646[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (463762+419904*(4597 + 32768 * k)) % 18874368 = 24451282 % 18874368
    omega
  · change (21696578866 + 154618822656 * k) = 5211442+4718592*(4597 + 32768 * k)
    omega


theorem ray27 (k : ℕ) : stock (3794435711794 + 19791209299968 * k) = (3794435711794 + 19791209299968 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(804144 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_186,.of243_186,Row314FootRank.b243_186[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(804144 + 4194304 * k)) % 2415919104 = 4267181458 % 2415919104
    omega
  · change (3794435711794 + 19791209299968 * k) = 8266546+4718592*(804144 + 4194304 * k)
    omega


theorem ray28 (k : ℕ) : stock (8022376204001074 + 15199648742375424 * k) = (8022376204001074 + 15199648742375424 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨458578,419904⟩,Row314JointCheap.book729_67,.of729_67,Row314JointCheap.book729_67[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2213753 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_186,.of243_186,Row314FootRank.b243_186[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (458578+419904*(2213753 + 4194304 * k)) % 2415919104 = 4267181458 % 2415919104
    omega
  · change (8022376204001074 + 15199648742375424 * k) = 3957645106+3623878656*(2213753 + 4194304 * k)
    omega


theorem ray29 (k : ℕ) : stock (17851560025906 + 29686813949952 * k) = (17851560025906 + 29686813949952 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨458578,419904⟩,Row314JointCheap.book729_67,.of729_67,Row314JointCheap.book729_67[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(4925 + 8192 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_269,.of729_269,Row314FootRank.b729_269[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (458578+419904*(4925 + 8192 * k)) % 4718592 = 6461074 % 4718592
    omega
  · change (17851560025906 + 29686813949952 * k) = 3957645106+3623878656*(4925 + 8192 * k)
    omega


theorem ray30 (k : ℕ) : stock (125585641234 + 231928233984 * k) = 2^30 * (125585641234 + 231928233984 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_205_18 unit_replace729_627_0 (4434,8192) (42,81) (by decide +kernel) k

theorem ray31 (k : ℕ) : stock (2003739005746 + 4947802324992 * k) = (2003739005746 + 4947802324992 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨470098,419904⟩,Row314JointCheap.book729_87,.of729_87,Row314JointCheap.book729_87[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(6634 + 16384 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_55,.of243_55,Row314FootRank.b243_55[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (470098+419904*(6634 + 16384 * k)) % 9437184 = 11581138 % 9437184
    omega
  · change (2003739005746 + 4947802324992 * k) = 338088754+301989888*(6634 + 16384 * k)
    omega


theorem ray32 (k : ℕ) : stock (6852332947762 + 9895604649984 * k) = (6852332947762 + 9895604649984 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨546706,419904⟩,Row314JointCheap.book729_220,.of729_220,Row314JointCheap.book729_220[3]'(by decide +kernel), List.getElem_mem (by decide +kernel),(11344 + 16384 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_65,.of243_65,Row314FootRank.b243_65[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (546706+419904*(11344 + 16384 * k)) % 28311552 = 35908498 % 28311552
    omega
  · change (6852332947762 + 9895604649984 * k) = 786368818+603979776*(11344 + 16384 * k)
    omega


theorem ray33 (k : ℕ) : stock (10856793106 + 77309411328 * k) = 2^30 * (10856793106 + 77309411328 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_69_0 unit_replace729_577_11 (2299,16384) (2,27) (by decide +kernel) k

theorem ray34 (k : ℕ) : stock (69517021860658 + 118747255799808 * k) = (69517021860658 + 118747255799808 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨237970,419904⟩,Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2455429 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_562,.of729_562,Row314FootRank.b729_562[16]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (237970+419904*(2455429 + 4194304 * k)) % 2415919104 = 4279077586 % 2415919104
    omega
  · change (69517021860658 + 118747255799808 * k) = 16044850+28311552*(2455429 + 4194304 * k)
    omega


theorem ray35 (k : ℕ) : stock (6966158303740978 + 20266198323167232 * k) = (6966158303740978 + 20266198323167232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨210898,139968⟩,Row314JointCheap.book243_123,.of243_123,Row314JointCheap.book243_123[14]'(by decide +kernel), List.getElem_mem (by decide +kernel),(90106 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_3458,.of6561_3458,Row314FootRank.b6561_3458[8]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (210898+139968*(90106 + 262144 * k)) % 150994944 = 230582098 % 150994944
    omega
  · change (6966158303740978 + 20266198323167232 * k) = 116486620210+77309411328*(90106 + 262144 * k)
    omega


theorem ray36 (k : ℕ) : stock (304034309938 + 4174708211712 * k) = (304034309938 + 4174708211712 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨483346,419904⟩,Row314JointCheap.book729_110,.of729_110,Row314JointCheap.book729_110[19]'(by decide +kernel), List.getElem_mem (by decide +kernel),(148 + 2048 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_22,.of243_22,Row314FootRank.b243_22[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (483346+419904*(148 + 2048 * k)) % 1179648 = 1287442 % 1179648
    omega
  · change (304034309938 + 4174708211712 * k) = 2346411826+2038431744*(148 + 2048 * k)
    omega


theorem ray37 (k : ℕ) : stock (1205834065691698 + 20266198323167232 * k) = (1205834065691698 + 20266198323167232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨210898,139968⟩,Row314JointCheap.book243_123,.of243_123,Row314JointCheap.book243_123[14]'(by decide +kernel), List.getElem_mem (by decide +kernel),(15596 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_334,.of729_334,Row314FootRank.b729_334[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (210898+139968*(15596 + 262144 * k)) % 150994944 = 220217554 % 150994944
    omega
  · change (1205834065691698 + 20266198323167232 * k) = 116486620210+77309411328*(15596 + 262144 * k)
    omega


theorem ray38 (k : ℕ) : stock (65945167570 + 86973087744 * k) = 2^30 * (65945167570 + 86973087744 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_184_12 unit_replace81_20_0 (12421,16384) (183,243) (by decide +kernel) k

theorem ray39 (k : ℕ) : stock (98137294354 + 173946175488 * k) = 2^30 * (98137294354 + 173946175488 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_189_18 unit_replace729_70_0 (4620,8192) (136,243) (by decide +kernel) k

theorem ray40 (k : ℕ) : stock (486070456114 + 463856467968 * k) = (486070456114 + 463856467968 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨485650,419904⟩,Row314JointCheap.book729_114,.of729_114,Row314JointCheap.book729_114[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(4291 + 4096 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_314,.of729_314,Row314FootRank.b729_314[7]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (485650+419904*(4291 + 4096 * k)) % 191102976 = 273469906 % 191102976
    omega
  · change (486070456114 + 463856467968 * k) = 130977586+113246208*(4291 + 4096 * k)
    omega


theorem ray41 (k : ℕ) : stock (18916624018 + 260919263232 * k) = 2^30 * (18916624018 + 260919263232 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_172_0 unit_tickets729_450_0 (9501,131072) (16,243) (by decide +kernel) k

theorem ray42 (k : ℕ) : stock (32413949074 + 14495514624 * k) = 2^30 * (32413949074 + 14495514624 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_257_18 unit_replace729_172_3 (1716,768) (0,1) (by decide +kernel) k

theorem ray43 (k : ℕ) : stock (18675625572658 + 158329674399744 * k) = (18675625572658 + 158329674399744 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(494734 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_240,.of243_240,Row314FootRank.b243_240[5]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(494734 + 4194304 * k)) % 2415919104 = 4804052626 % 2415919104
    omega
  · change (18675625572658 + 158329674399744 * k) = 42416434+37748736*(494734 + 4194304 * k)
    omega


theorem ray44 (k : ℕ) : stock (795175473970 + 1236950581248 * k) = (795175473970 + 1236950581248 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨470098,419904⟩,Row314JointCheap.book729_87,.of729_87,Row314JointCheap.book729_87[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2632 + 4096 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_155,.of729_155,Row314FootRank.b729_155[10]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (470098+419904*(2632 + 4096 * k)) % 7077888 = 8584786 % 7077888
    omega
  · change (795175473970 + 1236950581248 * k) = 338088754+301989888*(2632 + 4096 * k)
    omega


theorem ray45 (k : ℕ) : stock (2850689027890 + 29686813949952 * k) = (2850689027890 + 29686813949952 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(25172 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_81,.of243_81,Row314FootRank.b243_81[13]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(25172 + 262144 * k)) % 452984832 = 604362898 % 452984832
    omega
  · change (2850689027890 + 29686813949952 * k) = 55480114+113246208*(25172 + 262144 * k)
    omega


theorem ray46 (k : ℕ) : stock (10097006443570 + 19791209299968 * k) = (10097006443570 + 19791209299968 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨546706,419904⟩,Row314JointCheap.book729_220,.of729_220,Row314JointCheap.book729_220[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1069916 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_223,.of243_223,Row314FootRank.b243_223[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (546706+419904*(1069916 + 2097152 * k)) % 1207959552 = 2317520530 % 1207959552
    omega
  · change (10097006443570 + 19791209299968 * k) = 12287026+9437184*(1069916 + 2097152 * k)
    omega


theorem ray47 (k : ℕ) : stock (687231783730 + 927712935936 * k) = (687231783730 + 927712935936 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨377938,419904⟩,Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(24273 + 32768 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_21,.of2187_21,Row314FootRank.b2187_21[8]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (377938+419904*(24273 + 32768 * k)) % 56623104 = 57172114 % 56623104
    omega
  · change (687231783730 + 927712935936 * k) = 25482034+28311552*(24273 + 32768 * k)
    omega


end CollatzConjecture.Row314Exact30ComplementWallets
