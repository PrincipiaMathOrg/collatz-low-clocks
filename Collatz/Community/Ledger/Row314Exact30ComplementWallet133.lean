import Collatz.Community.Ledger.Row314RegisteredCarryWallet
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Exact30ComplementWallets
open Row314RegisteredCarryCharts (FootEntry UsedEntry)
open Row314Shared54Coupons (priced)
open Row314DirectAffineCoupons (stock)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private def foot_b243_51_2 : FootEntry :=
  ⟨⟨1355698,1119744⟩, Row314FootRank.b243_51[2]'(by decide +kernel),
    ⟨Row314FootRank.b243_51, .b243_51, .of243_51, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_119_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_119[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_119, .breplace243_119, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b6561_600_11 : FootEntry :=
  ⟨⟨32998834,30233088⟩, Row314FootRank.b6561_600[11]'(by decide +kernel),
    ⟨Row314FootRank.b6561_600, .b6561_600, .of6561_600, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_251_11 : FootEntry :=
  ⟨⟨4516786,3359232⟩, Row314FootRank.b729_251[11]'(by decide +kernel),
    ⟨Row314FootRank.b729_251, .b729_251, .of729_251, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_148_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_148[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_148, .breplace243_148, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b6561_1476_2 : FootEntry :=
  ⟨⟨37035442,30233088⟩, Row314FootRank.b6561_1476[2]'(by decide +kernel),
    ⟨Row314FootRank.b6561_1476, .b6561_1476, .of6561_1476, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_236_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_236[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_236, .breplace243_236, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_54_14 : FootEntry :=
  ⟨⟨3609010,3359232⟩, Row314FootRank.b729_54[14]'(by decide +kernel),
    ⟨Row314FootRank.b729_54, .b729_54, .of729_54, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_515_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_515[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_515, .breplace729_515, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_409_18 : FootEntry :=
  ⟨⟨5244850,3359232⟩, Row314FootRank.b729_409[18]'(by decide +kernel),
    ⟨Row314FootRank.b729_409, .b729_409, .of729_409, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_tickets243_68_0 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets243_68[0]'(by decide +kernel), ⟨Row314JointOwnOne.tickets243_68, .btickets243_68, List.getElem_mem (by decide +kernel)⟩⟩

theorem ray3192 (k : ℕ) : stock (30791246482 + 32614907904 * k) = 2^30 * (30791246482 + 32614907904 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_51_2 unit_replace243_119_0 (29,32) (24,27) (by decide +kernel) k

theorem ray3193 (k : ℕ) : stock (372372914736946 + 474989023199232 * k) = (372372914736946 + 474989023199232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨485650,419904⟩,Row314JointCheap.book729_114,.of729_114,Row314JointCheap.book729_114[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(3288170 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_3297,.of6561_3297,Row314FootRank.b6561_3297[14]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (485650+419904*(3288170 + 4194304 * k)) % 7247757312 = 10890089362 % 7247757312
    omega
  · change (372372914736946 + 474989023199232 * k) = 130977586+113246208*(3288170 + 4194304 * k)
    omega


theorem ray3194 (k : ℕ) : stock (642207132891442 + 633318697598976 * k) = (642207132891442 + 633318697598976 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(17012678 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b59049_2486,.of59049_2486,Row314FootRank.b59049_2486[16]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(17012678 + 16777216 * k)) % 2348273369088 = 4795418645650 % 2348273369088
    omega
  · change (642207132891442 + 633318697598976 * k) = 42416434+37748736*(17012678 + 16777216 * k)
    omega


theorem ray3195 (k : ℕ) : stock (99798578270002 + 237494511599616 * k) = (99798578270002 + 237494511599616 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨485650,419904⟩,Row314JointCheap.book729_114,.of729_114,Row314JointCheap.book729_114[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(881252 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b19683_6617,.of19683_6617,Row314FootRank.b19683_6617[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (485650+419904*(881252 + 2097152 * k)) % 1207959552 = 1614062098 % 1207959552
    omega
  · change (99798578270002 + 237494511599616 * k) = 130977586+113246208*(881252 + 2097152 * k)
    omega


theorem ray3196 (k : ℕ) : stock (32311688352562 + 59373627899904 * k) = (32311688352562 + 59373627899904 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨377938,419904⟩,Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1141289 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_531,.of729_531,Row314FootRank.b729_531[4]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (377938+419904*(1141289 + 2097152 * k)) % 1207959552 = 2088171154 % 1207959552
    omega
  · change (32311688352562 + 59373627899904 * k) = 25482034+28311552*(1141289 + 2097152 * k)
    omega


theorem ray3197 (k : ℕ) : stock (145687327331122 + 237494511599616 * k) = (145687327331122 + 237494511599616 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨237970,419904⟩,Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(5145861 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_1271,.of6561_1271,Row314FootRank.b6561_1271[6]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (237970+419904*(5145861 + 8388608 * k)) % 4831838208 = 5768014546 % 4831838208
    omega
  · change (145687327331122 + 237494511599616 * k) = 16044850+28311552*(5145861 + 8388608 * k)
    omega


theorem ray3198 (k : ℕ) : stock (54116706668338 + 79164837199872 * k) = (54116706668338 + 79164837199872 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2867205 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b27_9,.of27_9,Row314FootRank.b27_9[23]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(2867205 + 4194304 * k)) % 2415919104 = 3239595730 % 2415919104
    omega
  · change (54116706668338 + 79164837199872 * k) = 24366898+18874368*(2867205 + 4194304 * k)
    omega


theorem ray3199 (k : ℕ) : stock (1553170092850 + 9895604649984 * k) = (1553170092850 + 9895604649984 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨470098,419904⟩,Row314JointCheap.book729_87,.of729_87,Row314JointCheap.book729_87[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(5142 + 32768 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_102,.of243_102,Row314FootRank.b243_102[9]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (470098+419904*(5142 + 32768 * k)) % 18874368 = 26812882 % 18874368
    omega
  · change (1553170092850 + 9895604649984 * k) = 338088754+301989888*(5142 + 32768 * k)
    omega


theorem ray3200 (k : ℕ) : stock (468460359290674 + 949978046398464 * k) = (468460359290674 + 949978046398464 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨345682,419904⟩,Row314JointCheap.book729_600,.of729_600,Row314JointCheap.book729_600[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(4136653 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_357,.of729_357,Row314FootRank.b729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (345682+419904*(4136653 + 8388608 * k)) % 4831838208 = 7199408530 % 4831838208
    omega
  · change (468460359290674 + 949978046398464 * k) = 93228850+113246208*(4136653 + 8388608 * k)
    omega


theorem ray3201 (k : ℕ) : stock (42809649582898 + 237494511599616 * k) = (42809649582898 + 237494511599616 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨517906,419904⟩,Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1512090 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_888,.of2187_888,Row314FootRank.b2187_888[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (517906+419904*(1512090 + 8388608 * k)) % 4831838208 = 6794190226 % 4831838208
    omega
  · change (42809649582898 + 237494511599616 * k) = 34919218+28311552*(1512090 + 8388608 * k)
    omega


theorem ray3202 (k : ℕ) : stock (196095844329778 + 1266637395197952 * k) = (196095844329778 + 1266637395197952 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨210898,139968⟩,Row314JointCheap.book243_123,.of243_123,Row314JointCheap.book243_123[17]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2535 + 16384 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_452,.of729_452,Row314FootRank.b729_452[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (210898+139968*(2535 + 16384 * k)) % 9437184 = 15291154 % 9437184
    omega
  · change (196095844329778 + 1266637395197952 * k) = 116486613298+77309411328*(2535 + 16384 * k)
    omega


theorem ray3203 (k : ℕ) : stock (171974174482 + 260919263232 * k) = 2^30 * (171974174482 + 260919263232 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b6561_600_11 unit_replace243_119_0 (20,32) (479,729) (by decide +kernel) k

theorem ray3204 (k : ℕ) : stock (30081105298 + 220150628352 * k) = 2^30 * (30081105298 + 220150628352 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_251_11 unit_replace243_148_0 (1118,8192) (98,729) (by decide +kernel) k

theorem ray3205 (k : ℕ) : stock (18369508114 + 21743271936 * k) = 2^30 * (18369508114 + 21743271936 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b6561_1476_2 unit_replace243_236_0 (1729,2048) (5541,6561) (by decide +kernel) k

theorem ray3206 (k : ℕ) : stock (154803438341938 + 158329674399744 * k) = (154803438341938 + 158329674399744 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(8201780 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_5013,.of6561_5013,Row314FootRank.b6561_5013[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(8201780 + 8388608 * k)) % 4831838208 = 8523805330 % 4831838208
    omega
  · change (154803438341938 + 158329674399744 * k) = 24366898+18874368*(8201780 + 8388608 * k)
    omega


theorem ray3207 (k : ℕ) : stock (5674124818 + 130459631616 * k) = 2^30 * (5674124818 + 130459631616 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_54_14 unit_replace729_515_0 (88,2048) (30,729) (by decide +kernel) k

theorem ray3208 (k : ℕ) : stock (24106115890 + 309237645312 * k) = (24106115890 + 309237645312 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(5107 + 65536 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_201,.of243_201,Row314FootRank.b243_201[6]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(5107 + 65536 * k)) % 37748736 = 69004882 % 37748736
    omega
  · change (24106115890 + 309237645312 * k) = 8266546+4718592*(5107 + 65536 * k)
    omega


theorem ray3209 (k : ℕ) : stock (25222766344498 + 158329674399744 * k) = (25222766344498 + 158329674399744 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(668174 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_292,.of2187_292,Row314FootRank.b2187_292[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(668174 + 4194304 * k)) % 2415919104 = 2738710162 % 2415919104
    omega
  · change (25222766344498 + 158329674399744 * k) = 42416434+37748736*(668174 + 4194304 * k)
    omega


theorem ray3210 (k : ℕ) : stock (5152897815346 + 14843406974976 * k) = (5152897815346 + 14843406974976 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨377938,419904⟩,Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(182006 + 524288 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_159,.of2187_159,Row314FootRank.b2187_159[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (377938+419904*(182006 + 524288 * k)) % 301989888 = 323973586 % 301989888
    omega
  · change (5152897815346 + 14843406974976 * k) = 25482034+28311552*(182006 + 524288 * k)
    omega


theorem ray3211 (k : ℕ) : stock (205280663998258 + 474989023199232 * k) = (205280663998258 + 474989023199232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1812693 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_129,.of2187_129,Row314FootRank.b2187_129[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(1812693 + 4194304 * k)) % 2415919104 = 2558648530 % 2415919104
    omega
  · change (205280663998258 + 474989023199232 * k) = 55480114+113246208*(1812693 + 4194304 * k)
    omega


theorem ray3212 (k : ℕ) : stock (895321556029234 + 3799912185593856 * k) = (895321556029234 + 3799912185593856 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨345682,419904⟩,Row314JointCheap.book729_600,.of729_600,Row314JointCheap.book729_600[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(7905973 + 33554432 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_557,.of729_557,Row314FootRank.b729_557[10]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (345682+419904*(7905973 + 33554432 * k)) % 19327352832 = 34100050834 % 19327352832
    omega
  · change (895321556029234 + 3799912185593856 * k) = 93228850+113246208*(7905973 + 33554432 * k)
    omega


theorem ray3213 (k : ℕ) : stock (12586466553421618 + 15199648742375424 * k) = (12586466553421618 + 15199648742375424 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨458578,419904⟩,Row314JointCheap.book729_67,.of729_67,Row314JointCheap.book729_67[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(3473202 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_162,.of243_162,Row314FootRank.b243_162[14]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (458578+419904*(3473202 + 4194304 * k)) % 2415919104 = 4028570578 % 2415919104
    omega
  · change (12586466553421618 + 15199648742375424 * k) = 3957645106+3623878656*(3473202 + 4194304 * k)
    omega


theorem ray3214 (k : ℕ) : stock (278126549848882 + 474989023199232 * k) = (278126549848882 + 474989023199232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨517906,419904⟩,Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(9823782 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_209,.of729_209,Row314FootRank.b729_209[5]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (517906+419904*(9823782 + 16777216 * k)) % 28991029248 = 37310750866 % 28991029248
    omega
  · change (278126549848882 + 474989023199232 * k) = 34919218+28311552*(9823782 + 16777216 * k)
    omega


theorem ray3215 (k : ℕ) : stock (43873217938 + 220150628352 * k) = 2^30 * (43873217938 + 220150628352 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_409_18 unit_tickets243_68_0 (1631,8192) (144,729) (by decide +kernel) k

end CollatzConjecture.Row314Exact30ComplementWallets
