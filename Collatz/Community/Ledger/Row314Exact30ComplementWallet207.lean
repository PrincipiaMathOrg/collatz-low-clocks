import Collatz.Community.Ledger.Row314RegisteredCarryWallet
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Exact30ComplementWallets
open Row314RegisteredCarryCharts (FootEntry UsedEntry)
open Row314Shared54Coupons (priced)
open Row314DirectAffineCoupons (stock)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private def foot_b729_8_17 : FootEntry :=
  ⟨⟨3397042,3359232⟩, Row314FootRank.b729_8[17]'(by decide +kernel),
    ⟨Row314FootRank.b729_8, .b729_8, .of729_8, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_515_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_515[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_515, .breplace729_515, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_172_0 : FootEntry :=
  ⟨⟨1913266,1119744⟩, Row314FootRank.b243_172[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_172, .b243_172, .of243_172, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_508_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_508[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_508, .breplace729_508, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b2187_666_2 : FootEntry :=
  ⟨⟨13147570,10077696⟩, Row314FootRank.b2187_666[2]'(by decide +kernel),
    ⟨Row314FootRank.b2187_666, .b2187_666, .of2187_666, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace2187_2059_1 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace2187_2059[1]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace2187_2059, .breplace2187_2059, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_48_5 : FootEntry :=
  ⟨⟨1341874,1119744⟩, Row314FootRank.b243_48[5]'(by decide +kernel),
    ⟨Row314FootRank.b243_48, .b243_48, .of243_48, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_129_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_129[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_129, .breplace243_129, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_107_0 : FootEntry :=
  ⟨⟨1613746,1119744⟩, Row314FootRank.b243_107[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_107, .b243_107, .of243_107, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_443_3 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_443[3]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_443, .breplace729_443, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_212_29 : FootEntry :=
  ⟨⟨2097586,1119744⟩, Row314FootRank.b243_212[29]'(by decide +kernel),
    ⟨Row314FootRank.b243_212, .b243_212, .of243_212, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_228_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_228[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_228, .breplace729_228, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_535_14 : FootEntry :=
  ⟨⟨5825458,3359232⟩, Row314FootRank.b729_535[14]'(by decide +kernel),
    ⟨Row314FootRank.b729_535, .b729_535, .of729_535, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_168_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_168[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_168, .breplace243_168, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b27_13_18 : FootEntry :=
  ⟨⟨185266,124416⟩, Row314FootRank.b27_13[18]'(by decide +kernel),
    ⟨Row314FootRank.b27_13, .b27_13, .of27_13, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_209_9 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_209[9]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_209, .breplace729_209, List.getElem_mem (by decide +kernel)⟩⟩

theorem ray4968 (k : ℕ) : stock (14104245970 + 92876046336 * k) = 2^30 * (14104245970 + 92876046336 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_8_17 unit_replace729_515_0 (310,2048) (109,729) (by decide +kernel) k

theorem ray4969 (k : ℕ) : stock (126981756981531442 + 182395784908505088 * k) = (126981756981531442 + 182395784908505088 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨470098,419904⟩,Row314JointCheap.book729_87,.of729_87,Row314JointCheap.book729_87[15]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2920023 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b81_42,.of81_42,Row314FootRank.b81_42[27]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (470098+419904*(2920023 + 4194304 * k)) % 2415919104 = 3674741266 % 2415919104
    omega
  · change (126981756981531442 + 182395784908505088 * k) = 48684782386+43486543872*(2920023 + 4194304 * k)
    omega


theorem ray4970 (k : ℕ) : stock (57282537106 + 130459631616 * k) = 2^30 * (57282537106 + 130459631616 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_172_0 unit_replace729_508_0 (28774,65536) (105,243) (by decide +kernel) k

theorem ray4971 (k : ℕ) : stock (95731516882 + 130459631616 * k) = 2^30 * (95731516882 + 130459631616 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b2187_666_2 unit_replace2187_2059_1 (6010,8192) (532,729) (by decide +kernel) k

theorem ray4972 (k : ℕ) : stock (698586600231730 + 1266637395197952 * k) = (698586600231730 + 1266637395197952 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨470098,419904⟩,Row314JointCheap.book729_87,.of729_87,Row314JointCheap.book729_87[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2313277 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_491,.of729_491,Row314FootRank.b729_491[21]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (470098+419904*(2313277 + 4194304 * k)) % 21743271936 = 36394042258 % 21743271936
    omega
  · change (698586600231730 + 1266637395197952 * k) = 338088754+301989888*(2313277 + 4194304 * k)
    omega


theorem ray4973 (k : ℕ) : stock (56585435986 + 97844723712 * k) = 2^30 * (56585435986 + 97844723712 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_48_5 unit_replace243_129_0 (591,1024) (139,243) (by decide +kernel) k

theorem ray4974 (k : ℕ) : stock (6615068479282 + 29686813949952 * k) = (6615068479282 + 29686813949952 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨485650,419904⟩,Row314JointCheap.book729_114,.of729_114,Row314JointCheap.book729_114[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(58412 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_322,.of729_322,Row314FootRank.b729_322[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (485650+419904*(58412 + 262144 * k)) % 150994944 = 217732114 % 150994944
    omega
  · change (6615068479282 + 29686813949952 * k) = 130977586+113246208*(58412 + 262144 * k)
    omega


theorem ray4975 (k : ℕ) : stock (61008506818354 + 79164837199872 * k) = (61008506818354 + 79164837199872 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨569170,419904⟩,Row314JointCheap.book729_259,.of729_259,Row314JointCheap.book729_259[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(12625 + 16384 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_65,.of243_65,Row314FootRank.b243_65[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (569170+419904*(12625 + 16384 * k)) % 28311552 = 35908498 % 28311552
    omega
  · change (61008506818354 + 79164837199872 * k) = 6549442354+4831838208*(12625 + 16384 * k)
    omega


theorem ray4976 (k : ℕ) : stock (7049974349878066 + 40532396646334464 * k) = (7049974349878066 + 40532396646334464 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨62417746,34012224⟩,Row314JointCheap.book59049_49315,.of59049_49315,Row314JointCheap.book59049_49315[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(45594 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_157,.of243_157,Row314FootRank.b243_157[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (62417746+34012224*(45594 + 262144 * k)) % 150994944 = 248678866 % 150994944
    omega
  · change (7049974349878066 + 40532396646334464 * k) = 283749700402+154618822656*(45594 + 262144 * k)
    omega


theorem ray4977 (k : ℕ) : stock (151250511250 + 231928233984 * k) = 2^30 * (151250511250 + 231928233984 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_107_0 unit_replace729_443_3 (21368,32768) (16,27) (by decide +kernel) k

theorem ray4978 (k : ℕ) : stock (20839495762 + 43486543872 * k) = 2^30 * (20839495762 + 43486543872 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_212_29 unit_replace729_228_0 (1961,4096) (3,9) (by decide +kernel) k

theorem ray4979 (k : ℕ) : stock (56880752338 + 65229815808 * k) = 2^30 * (56880752338 + 65229815808 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_535_14 unit_replace243_168_0 (3570,4096) (634,729) (by decide +kernel) k

theorem ray4980 (k : ℕ) : stock (19266243120946 + 39582418599936 * k) = (19266243120946 + 39582418599936 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1020761 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_606,.of729_606,Row314FootRank.b729_606[18]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(1020761 + 2097152 * k)) % 1207959552 = 2212447186 % 1207959552
    omega
  · change (19266243120946 + 39582418599936 * k) = 24366898+18874368*(1020761 + 2097152 * k)
    omega


theorem ray4981 (k : ℕ) : stock (1087610415634738 + 5066549580791808 * k) = (1087610415634738 + 5066549580791808 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨5892562,3779136⟩,Row314JointCheap.book6561_3669,.of6561_3669,Row314JointCheap.book6561_3669[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(28135 + 131072 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_101,.of243_101,Row314FootRank.b243_101[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (5892562+3779136*(28135 + 131072 * k)) % 75497472 = 106940818 % 75497472
    omega
  · change (1087610415634738 + 5066549580791808 * k) = 60271778098+38654705664*(28135 + 131072 * k)
    omega


theorem ray4982 (k : ℕ) : stock (24925516477977394 + 40532396646334464 * k) = (24925516477977394 + 40532396646334464 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨483346,419904⟩,Row314JointCheap.book729_110,.of729_110,Row314JointCheap.book729_110[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(5158598 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_219,.of729_219,Row314FootRank.b729_219[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (483346+419904*(5158598 + 8388608 * k)) % 4831838208 = 6284738962 % 4831838208
    omega
  · change (24925516477977394 + 40532396646334464 * k) = 5561865010+4831838208*(5158598 + 8388608 * k)
    omega


theorem ray4983 (k : ℕ) : stock (1418244378418 + 39582418599936 * k) = (1418244378418 + 39582418599936 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(75140 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_29,.of243_29,Row314FootRank.b243_29[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(75140 + 2097152 * k)) % 1207959552 = 1353139858 % 1207959552
    omega
  · change (1418244378418 + 39582418599936 * k) = 24366898+18874368*(75140 + 2097152 * k)
    omega


theorem ray4984 (k : ℕ) : stock (354911517987634 + 474989023199232 * k) = (354911517987634 + 474989023199232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨377938,419904⟩,Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(12535925 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_1549,.of2187_1549,Row314FootRank.b2187_1549[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (377938+419904*(12535925 + 16777216 * k)) % 9663676416 = 16509135250 % 9663676416
    omega
  · change (354911517987634 + 474989023199232 * k) = 25482034+28311552*(12535925 + 16777216 * k)
    omega


theorem ray4985 (k : ℕ) : stock (335774182546 + 260919263232 * k) = 2^30 * (335774182546 + 260919263232 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b27_13_18 unit_replace729_209_9 (4446,3456) (0,1) (by decide +kernel) k

theorem ray4986 (k : ℕ) : stock (128346010997554 + 237494511599616 * k) = (128346010997554 + 237494511599616 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨517906,419904⟩,Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(4533343 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_234,.of243_234,Row314FootRank.b243_234[17]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (517906+419904*(4533343 + 8388608 * k)) % 4831838208 = 9488799442 % 4831838208
    omega
  · change (128346010997554 + 237494511599616 * k) = 34919218+28311552*(4533343 + 8388608 * k)
    omega


theorem ray4987 (k : ℕ) : stock (351598790785330 + 1266637395197952 * k) = (351598790785330 + 1266637395197952 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(9314186 + 33554432 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_785,.of2187_785,Row314FootRank.b2187_785[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(9314186 + 33554432 * k)) % 19327352832 = 26266510738 % 19327352832
    omega
  · change (351598790785330 + 1266637395197952 * k) = 42416434+37748736*(9314186 + 33554432 * k)
    omega


theorem ray4988 (k : ℕ) : stock (6874793282589490 + 10133099161583616 * k) = (6874793282589490 + 10133099161583616 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨483346,419904⟩,Row314JointCheap.book729_110,.of729_110,Row314JointCheap.book729_110[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1422810 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_1289,.of2187_1289,Row314FootRank.b2187_1289[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (483346+419904*(1422810 + 2097152 * k)) % 1207959552 = 1920034450 % 1207959552
    omega
  · change (6874793282589490 + 10133099161583616 * k) = 5561865010+4831838208*(1422810 + 2097152 * k)
    omega


theorem ray4989 (k : ℕ) : stock (625452784717618 + 949978046398464 * k) = (625452784717618 + 949978046398464 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨345682,419904⟩,Row314JointCheap.book729_600,.of729_600,Row314JointCheap.book729_600[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(5522946 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_234,.of243_234,Row314FootRank.b243_234[17]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (345682+419904*(5522946 + 8388608 * k)) % 4831838208 = 9488799442 % 4831838208
    omega
  · change (625452784717618 + 949978046398464 * k) = 93228850+113246208*(5522946 + 8388608 * k)
    omega


theorem ray4990 (k : ℕ) : stock (8590025696050 + 9895604649984 * k) = (8590025696050 + 9895604649984 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1820462 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_597,.of729_597,Row314FootRank.b729_597[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(1820462 + 2097152 * k)) % 1207959552 = 2197533970 % 1207959552
    omega
  · change (8590025696050 + 9895604649984 * k) = 8266546+4718592*(1820462 + 2097152 * k)
    omega


theorem ray4991 (k : ℕ) : stock (4447941829426 + 9895604649984 * k) = (4447941829426 + 9895604649984 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(942640 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_164,.of243_164,Row314FootRank.b243_164[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(942640 + 2097152 * k)) % 1207959552 = 2024228242 % 1207959552
    omega
  · change (4447941829426 + 9895604649984 * k) = 8266546+4718592*(942640 + 2097152 * k)
    omega


end CollatzConjecture.Row314Exact30ComplementWallets
