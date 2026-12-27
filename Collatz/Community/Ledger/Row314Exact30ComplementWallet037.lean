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

private def unit_replace243_211_13 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_211[13]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_211, .breplace243_211, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_217_0 : FootEntry :=
  ⟨⟨2120626,1119744⟩, Row314FootRank.b243_217[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_217, .b243_217, .of243_217, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_158_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_158[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_158, .breplace243_158, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_78_15 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_78[15]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_78, .breplace243_78, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_409_18 : FootEntry :=
  ⟨⟨5244850,3359232⟩, Row314FootRank.b729_409[18]'(by decide +kernel),
    ⟨Row314FootRank.b729_409, .b729_409, .of729_409, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_515_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_515[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_515, .breplace729_515, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_88_17 : FootEntry :=
  ⟨⟨1526194,1119744⟩, Row314FootRank.b243_88[17]'(by decide +kernel),
    ⟨Row314FootRank.b243_88, .b243_88, .of243_88, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_236_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_236[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_236, .breplace243_236, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_264_8 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_264[8]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_264, .breplace729_264, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_23_0 : FootEntry :=
  ⟨⟨1226674,1119744⟩, Row314FootRank.b243_23[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_23, .b243_23, .of243_23, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_578_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_578[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_578, .breplace729_578, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_155_10 : FootEntry :=
  ⟨⟨4074418,3359232⟩, Row314FootRank.b729_155[10]'(by decide +kernel),
    ⟨Row314FootRank.b729_155, .b729_155, .of729_155, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_134_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_134[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_134, .breplace243_134, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_411_8 : FootEntry :=
  ⟨⟨5254066,3359232⟩, Row314FootRank.b729_411[8]'(by decide +kernel),
    ⟨Row314FootRank.b729_411, .b729_411, .of729_411, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

theorem ray888 (k : ℕ) : stock (21872277098290 + 59373627899904 * k) = (21872277098290 + 59373627899904 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨485650,419904⟩,Row314JointCheap.book729_114,.of729_114,Row314JointCheap.book729_114[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(193138 + 524288 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_402,.of729_402,Row314FootRank.b729_402[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (485650+419904*(193138 + 524288 * k)) % 301989888 = 468604306 % 301989888
    omega
  · change (21872277098290 + 59373627899904 * k) = 130977586+113246208*(193138 + 524288 * k)
    omega


theorem ray889 (k : ℕ) : stock (24625677970 + 43486543872 * k) = 2^30 * (24625677970 + 43486543872 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_73_0 unit_replace243_211_13 (37110,65536) (44,81) (by decide +kernel) k

theorem ray890 (k : ℕ) : stock (733424859442 + 1236950581248 * k) = (733424859442 + 1236950581248 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(19428 + 32768 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_179,.of729_179,Row314FootRank.b729_179[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(19428 + 32768 * k)) % 18874368 = 23514130 % 18874368
    omega
  · change (733424859442 + 1236950581248 * k) = 42416434+37748736*(19428 + 32768 * k)
    omega


theorem ray891 (k : ℕ) : stock (2712375972658 + 3710851743744 * k) = (2712375972658 + 3710851743744 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨237970,419904⟩,Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(95804 + 131072 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_206,.of243_206,Row314FootRank.b243_206[11]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (237970+419904*(95804 + 131072 * k)) % 75497472 = 139563154 % 75497472
    omega
  · change (2712375972658 + 3710851743744 * k) = 16044850+28311552*(95804 + 131072 * k)
    omega


theorem ray892 (k : ℕ) : stock (38467225234 + 130459631616 * k) = 2^30 * (38467225234 + 130459631616 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_217_0 unit_replace243_158_0 (19322,65536) (70,243) (by decide +kernel) k

theorem ray893 (k : ℕ) : stock (50134875623218 + 158329674399744 * k) = (50134875623218 + 158329674399744 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2656240 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_1830,.of2187_1830,Row314FootRank.b2187_1830[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(2656240 + 8388608 * k)) % 4831838208 = 8875393426 % 4831838208
    omega
  · change (50134875623218 + 158329674399744 * k) = 24366898+18874368*(2656240 + 8388608 * k)
    omega


theorem ray894 (k : ℕ) : stock (6327647916850 + 14843406974976 * k) = (6327647916850 + 14843406974976 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨237970,419904⟩,Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(223500 + 524288 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_386,.of729_386,Row314FootRank.b729_386[8]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (237970+419904*(223500 + 524288 * k)) % 2717908992 = 4157785234 % 2717908992
    omega
  · change (6327647916850 + 14843406974976 * k) = 16044850+28311552*(223500 + 524288 * k)
    omega


theorem ray895 (k : ℕ) : stock (25540008661810 + 29686813949952 * k) = (25540008661810 + 29686813949952 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨237970,419904⟩,Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(902105 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_41,.of243_41,Row314FootRank.b243_41[9]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (237970+419904*(902105 + 1048576 * k)) % 603979776 = 706396114 % 603979776
    omega
  · change (25540008661810 + 29686813949952 * k) = 16044850+28311552*(902105 + 1048576 * k)
    omega


theorem ray896 (k : ℕ) : stock (65161196872498 + 79164837199872 * k) = (65161196872498 + 79164837199872 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(13809456 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_299,.of6561_299,Row314FootRank.b6561_299[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(13809456 + 16777216 * k)) % 9663676416 = 10104374674 % 9663676416
    omega
  · change (65161196872498 + 79164837199872 * k) = 8266546+4718592*(13809456 + 16777216 * k)
    omega


theorem ray897 (k : ℕ) : stock (114161919634 + 260919263232 * k) = 2^30 * (114161919634 + 260919263232 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_217_0 unit_replace243_78_15 (57347,131072) (104,243) (by decide +kernel) k

theorem ray898 (k : ℕ) : stock (53279067538 + 55037657088 * k) = 2^30 * (53279067538 + 55037657088 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_409_18 unit_replace729_515_0 (1981,2048) (704,729) (by decide +kernel) k

theorem ray899 (k : ℕ) : stock (15348286738 + 19327352832 * k) = 2^30 * (15348286738 + 19327352832 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_88_17 unit_replace243_236_0 (1625,2048) (191,243) (by decide +kernel) k

theorem ray900 (k : ℕ) : stock (63241995538 + 77309411328 * k) = 2^30 * (63241995538 + 77309411328 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_88_17 unit_replace729_264_8 (6700,8192) (5,9) (by decide +kernel) k

theorem ray901 (k : ℕ) : stock (27228860434 + 154618822656 * k) = 2^30 * (27228860434 + 154618822656 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_23_0 unit_replace729_578_0 (11540,65536) (41,243) (by decide +kernel) k

theorem ray902 (k : ℕ) : stock (12682507723570 + 39582418599936 * k) = (12682507723570 + 39582418599936 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2687772 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_1262,.of2187_1262,Row314FootRank.b2187_1262[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(2687772 + 8388608 * k)) % 4831838208 = 7620485266 % 4831838208
    omega
  · change (12682507723570 + 39582418599936 * k) = 8266546+4718592*(2687772 + 8388608 * k)
    omega


theorem ray903 (k : ℕ) : stock (32892452434 + 57982058496 * k) = 2^30 * (32892452434 + 57982058496 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_155_10 unit_replace243_134_0 (4646,8192) (413,729) (by decide +kernel) k

theorem ray904 (k : ℕ) : stock (34340966028082 + 59373627899904 * k) = (34340966028082 + 59373627899904 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨237970,419904⟩,Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1212966 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b81_52,.of81_52,Row314FootRank.b81_52[3]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (237970+419904*(1212966 + 2097152 * k)) % 1207959552 = 1986501394 % 1207959552
    omega
  · change (34340966028082 + 59373627899904 * k) = 16044850+28311552*(1212966 + 2097152 * k)
    omega


theorem ray905 (k : ℕ) : stock (3416842883890 + 3710851743744 * k) = (3416842883890 + 3710851743744 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨517906,419904⟩,Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(120686 + 131072 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_176,.of729_176,Row314FootRank.b729_176[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (517906+419904*(120686 + 131072 * k)) % 75497472 = 93745810 % 75497472
    omega
  · change (3416842883890 + 3710851743744 * k) = 34919218+28311552*(120686 + 131072 * k)
    omega


theorem ray906 (k : ℕ) : stock (1416084378418 + 7421703487488 * k) = (1416084378418 + 7421703487488 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨377938,419904⟩,Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(50017 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_23,.of243_23,Row314FootRank.b243_23[2]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (377938+419904*(50017 + 262144 * k)) % 150994944 = 165414034 % 150994944
    omega
  · change (1416084378418 + 7421703487488 * k) = 25482034+28311552*(50017 + 262144 * k)
    omega


theorem ray907 (k : ℕ) : stock (57475731670066 + 66795331387392 * k) = (57475731670066 + 66795331387392 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨210898,139968⟩,Row314JointCheap.book243_123,.of243_123,Row314JointCheap.book243_123[13]'(by decide +kernel), List.getElem_mem (by decide +kernel),(3523 + 4096 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_23,.of243_23,Row314FootRank.b243_23[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (210898+139968*(3523 + 4096 * k)) % 2359296 = 2584594 % 2359296
    omega
  · change (57475731670066 + 66795331387392 * k) = 24571397170+16307453952*(3523 + 4096 * k)
    omega


theorem ray908 (k : ℕ) : stock (84576738530098 + 118747255799808 * k) = (84576738530098 + 118747255799808 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨377938,419904⟩,Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2987357 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_490,.of2187_490,Row314FootRank.b2187_490[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (377938+419904*(2987357 + 4194304 * k)) % 2415919104 = 2957435794 % 2415919104
    omega
  · change (84576738530098 + 118747255799808 * k) = 25482034+28311552*(2987357 + 4194304 * k)
    omega


theorem ray909 (k : ℕ) : stock (315260245693234 + 474989023199232 * k) = (315260245693234 + 474989023199232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨237970,419904⟩,Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(11135392 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_207,.of243_207,Row314FootRank.b243_207[20]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (237970+419904*(11135392 + 16777216 * k)) % 9663676416 = 17903847826 % 9663676416
    omega
  · change (315260245693234 + 474989023199232 * k) = 16044850+28311552*(11135392 + 16777216 * k)
    omega


theorem ray910 (k : ℕ) : stock (144351889426 + 173946175488 * k) = 2^30 * (144351889426 + 173946175488 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_411_8 unit_replace243_236_0 (1698,2048) (603,729) (by decide +kernel) k

theorem ray911 (k : ℕ) : stock (262401393970 + 1236950581248 * k) = (262401393970 + 1236950581248 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨463762,419904⟩,Row314JointCheap.book729_76,.of729_76,Row314JointCheap.book729_76[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(55609 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_157,.of243_157,Row314FootRank.b243_157[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (463762+419904*(55609 + 262144 * k)) % 150994944 = 248678866 % 150994944
    omega
  · change (262401393970 + 1236950581248 * k) = 5211442+4718592*(55609 + 262144 * k)
    omega


end CollatzConjecture.Row314Exact30ComplementWallets
