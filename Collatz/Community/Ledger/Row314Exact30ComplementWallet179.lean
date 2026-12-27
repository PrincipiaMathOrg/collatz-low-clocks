import Collatz.Community.Ledger.Row314RegisteredCarryWallet
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Exact30ComplementWallets
open Row314RegisteredCarryCharts (FootEntry UsedEntry)
open Row314Shared54Coupons (priced)
open Row314DirectAffineCoupons (stock)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private def foot_b19683_11436_22 : FootEntry :=
  ⟨⟨143397298,90699264⟩, Row314FootRank.b19683_11436[22]'(by decide +kernel),
    ⟨Row314FootRank.b19683_11436, .b19683_11436, .of19683_11436, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_119_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_119[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_119, .breplace243_119, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b81_19_0 : FootEntry :=
  ⟨⟨461746,373248⟩, Row314FootRank.b81_19[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_19, .b81_19, .of81_19, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_676_6 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_676[6]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_676, .breplace729_676, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b2187_20_12 : FootEntry :=
  ⟨⟨10170802,10077696⟩, Row314FootRank.b2187_20[12]'(by decide +kernel),
    ⟨Row314FootRank.b2187_20, .b2187_20, .of2187_20, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_124_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_124[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_124, .breplace243_124, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_86_0 : FootEntry :=
  ⟨⟨3756466,3359232⟩, Row314FootRank.b729_86[0]'(by decide +kernel),
    ⟨Row314FootRank.b729_86, .b729_86, .of729_86, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_110_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_110[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_110, .breplace243_110, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_217_0 : FootEntry :=
  ⟨⟨2120626,1119744⟩, Row314FootRank.b243_217[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_217, .b243_217, .of243_217, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_272_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_272[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_272, .breplace729_272, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b81_73_0 : FootEntry :=
  ⟨⟨710578,373248⟩, Row314FootRank.b81_73[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_73, .b81_73, .of81_73, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_217_13 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_217[13]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_217, .breplace243_217, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b81_64_0 : FootEntry :=
  ⟨⟨669106,373248⟩, Row314FootRank.b81_64[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_64, .b81_64, .of81_64, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace2187_1834_5 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace2187_1834[5]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace2187_1834, .breplace2187_1834, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_509_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_509[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_509, .breplace729_509, List.getElem_mem (by decide +kernel)⟩⟩

theorem ray4296 (k : ℕ) : stock (39837010834 + 110075314176 * k) = 2^30 * (39837010834 + 110075314176 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b19683_11436_22 unit_replace243_119_0 (10,32) (790,2187) (by decide +kernel) k

theorem ray4297 (k : ℕ) : stock (58730715795250 + 316659348799488 * k) = (58730715795250 + 316659348799488 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(3111664 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_151,.of729_151,Row314FootRank.b729_151[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(3111664 + 16777216 * k)) % 9663676416 = 11668062610 % 9663676416
    omega
  · change (58730715795250 + 316659348799488 * k) = 24366898+18874368*(3111664 + 16777216 * k)
    omega


theorem ray4298 (k : ℕ) : stock (38421145234 + 86973087744 * k) = 2^30 * (38421145234 + 86973087744 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_19_0 unit_replace729_676_6 (57901,131072) (10,27) (by decide +kernel) k

theorem ray4299 (k : ℕ) : stock (600373628722 + 347892350976 * k) = (600373628722 + 347892350976 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(5301 + 3072 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_1587,.of2187_1587,Row314FootRank.b2187_1587[8]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(5301 + 3072 * k)) % 1289945088 = 2226116818 % 1289945088
    omega
  · change (600373628722 + 347892350976 * k) = 55480114+113246208*(5301 + 3072 * k)
    omega


theorem ray4300 (k : ℕ) : stock (32073498514 + 86973087744 * k) = 2^30 * (32073498514 + 86973087744 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b2187_20_12 unit_replace243_124_0 (6041,16384) (805,2187) (by decide +kernel) k

theorem ray4301 (k : ℕ) : stock (1272410545858354 + 2533274790395904 * k) = (1272410545858354 + 2533274790395904 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨447634,419904⟩,Row314JointCheap.book729_48,.of729_48,Row314JointCheap.book729_48[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(8426841 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_39,.of243_39,Row314FootRank.b243_39[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (447634+419904*(8426841 + 16777216 * k)) % 9663676416 = 11222799058 % 9663676416
    omega
  · change (1272410545858354 + 2533274790395904 * k) = 160966450+150994944*(8426841 + 16777216 * k)
    omega


theorem ray4302 (k : ℕ) : stock (226663959250 + 231928233984 * k) = 2^30 * (226663959250 + 231928233984 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_86_0 unit_replace243_110_0 (16011,16384) (711,729) (by decide +kernel) k

theorem ray4303 (k : ℕ) : stock (112655418577714 + 118747255799808 * k) = (112655418577714 + 118747255799808 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨237970,419904⟩,Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(3979132 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_146,.of243_146,Row314FootRank.b243_146[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (237970+419904*(3979132 + 4194304 * k)) % 2415919104 = 3869499538 % 2415919104
    omega
  · change (112655418577714 + 118747255799808 * k) = 16044850+28311552*(3979132 + 4194304 * k)
    omega


theorem ray4304 (k : ℕ) : stock (10400966290 + 130459631616 * k) = 2^30 * (10400966290 + 130459631616 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_217_0 unit_replace729_272_0 (5223,65536) (17,243) (by decide +kernel) k

theorem ray4305 (k : ℕ) : stock (43429414546 + 43486543872 * k) = 2^30 * (43429414546 + 43486543872 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_73_0 unit_replace243_217_13 (65448,65536) (79,81) (by decide +kernel) k

theorem ray4306 (k : ℕ) : stock (734943142794034 + 949978046398464 * k) = (734943142794034 + 949978046398464 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨377938,419904⟩,Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(25959125 + 33554432 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_718,.of729_718,Row314FootRank.b729_718[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (377938+419904*(25959125 + 33554432 * k)) % 19327352832 = 38368510354 % 19327352832
    omega
  · change (734943142794034 + 949978046398464 * k) = 25482034+28311552*(25959125 + 33554432 * k)
    omega


theorem ray4307 (k : ℕ) : stock (14702318244658 + 474989023199232 * k) = (14702318244658 + 474989023199232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨237970,419904⟩,Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(519304 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b19683_11115,.of19683_11115,Row314FootRank.b19683_11115[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (237970+419904*(519304 + 16777216 * k)) % 9663676416 = 15120860050 % 9663676416
    omega
  · change (14702318244658 + 474989023199232 * k) = 16044850+28311552*(519304 + 16777216 * k)
    omega


theorem ray4308 (k : ℕ) : stock (306621562392370 + 949978046398464 * k) = (306621562392370 + 949978046398464 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨345682,419904⟩,Row314JointCheap.book729_600,.of729_600,Row314JointCheap.book729_600[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2707565 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_315,.of729_315,Row314FootRank.b729_315[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (345682+419904*(2707565 + 8388608 * k)) % 14495514624 = 20763093394 % 14495514624
    omega
  · change (306621562392370 + 949978046398464 * k) = 93228850+113246208*(2707565 + 8388608 * k)
    omega


theorem ray4309 (k : ℕ) : stock (3297182728752946 + 3799912185593856 * k) = (3297182728752946 + 3799912185593856 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨485650,419904⟩,Row314JointCheap.book729_114,.of729_114,Row314JointCheap.book729_114[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(29115170 + 33554432 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_403,.of729_403,Row314FootRank.b729_403[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (485650+419904*(29115170 + 33554432 * k)) % 19327352832 = 30017192338 % 19327352832
    omega
  · change (3297182728752946 + 3799912185593856 * k) = 130977586+113246208*(29115170 + 33554432 * k)
    omega


theorem ray4310 (k : ℕ) : stock (359805626002 + 195689447424 * k) = 2^30 * (359805626002 + 195689447424 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_64_0 unit_replace2187_1834_5 (542240,294912) (0,1) (by decide +kernel) k

theorem ray4311 (k : ℕ) : stock (44913303364402 + 158329674399744 * k) = (44913303364402 + 158329674399744 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(9518368 + 33554432 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_193,.of243_193,Row314FootRank.b243_193[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(9518368 + 33554432 * k)) % 19327352832 = 34694201746 % 19327352832
    omega
  · change (44913303364402 + 158329674399744 * k) = 8266546+4718592*(9518368 + 33554432 * k)
    omega


theorem ray4312 (k : ℕ) : stock (10268680075570 + 79164837199872 * k) = (10268680075570 + 79164837199872 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(272026 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_136,.of243_136,Row314FootRank.b243_136[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(272026 + 2097152 * k)) % 1207959552 = 1885038994 % 1207959552
    omega
  · change (10268680075570 + 79164837199872 * k) = 42416434+37748736*(272026 + 2097152 * k)
    omega


theorem ray4313 (k : ℕ) : stock (65504668081471282 + 81064793292668928 * k) = (65504668081471282 + 81064793292668928 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨796114,419904⟩,Row314JointCheap.book729_653,.of729_653,Row314JointCheap.book729_653[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(3389219 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_260,.of729_260,Row314FootRank.b729_260[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (796114+419904*(3389219 + 4194304 * k)) % 7247757312 = 9834735250 % 7247757312
    omega
  · change (65504668081471282 + 81064793292668928 * k) = 36643553074+19327352832*(3389219 + 4194304 * k)
    omega


theorem ray4314 (k : ℕ) : stock (899545434439474 + 5066549580791808 * k) = (899545434439474 + 5066549580791808 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨547858,419904⟩,Row314JointCheap.book729_222,.of729_222,Row314JointCheap.book729_222[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(23270 + 131072 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_314,.of729_314,Row314FootRank.b729_314[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (547858+419904*(23270 + 131072 * k)) % 75497472 = 108037522 % 75497472
    omega
  · change (899545434439474 + 5066549580791808 * k) = 50433638194+38654705664*(23270 + 131072 * k)
    omega


theorem ray4315 (k : ℕ) : stock (215907014809534258 + 486388759756013568 * k) = (215907014809534258 + 486388759756013568 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨547858,419904⟩,Row314JointCheap.book729_222,.of729_222,Row314JointCheap.book729_222[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1861842 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_146,.of243_146,Row314FootRank.b243_146[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (547858+419904*(1861842 + 4194304 * k)) % 2415919104 = 3869499538 % 2415919104
    omega
  · change (215907014809534258 + 486388759756013568 * k) = 151300914994+115964116992*(1861842 + 4194304 * k)
    omega


theorem ray4316 (k : ℕ) : stock (801805919795506 + 2533274790395904 * k) = (801805919795506 + 2533274790395904 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(21240602 + 67108864 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_536,.of729_536,Row314FootRank.b729_536[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(21240602 + 67108864 * k)) % 38654705664 = 67086616978 % 38654705664
    omega
  · change (801805919795506 + 2533274790395904 * k) = 42416434+37748736*(21240602 + 67108864 * k)
    omega


theorem ray4317 (k : ℕ) : stock (8293545464626 + 14843406974976 * k) = (8293545464626 + 14843406974976 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨237970,419904⟩,Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(292938 + 524288 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_232,.of729_232,Row314FootRank.b729_232[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (237970+419904*(292938 + 524288 * k)) % 301989888 = 398181394 % 301989888
    omega
  · change (8293545464626 + 14843406974976 * k) = 16044850+28311552*(292938 + 524288 * k)
    omega


theorem ray4318 (k : ℕ) : stock (170878013706034 + 1899956092796928 * k) = (170878013706034 + 1899956092796928 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨485650,419904⟩,Row314JointCheap.book729_114,.of729_114,Row314JointCheap.book729_114[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1508906 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b19683_11115,.of19683_11115,Row314FootRank.b19683_11115[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (485650+419904*(1508906 + 16777216 * k)) % 9663676416 = 15120860050 % 9663676416
    omega
  · change (170878013706034 + 1899956092796928 * k) = 130977586+113246208*(1508906 + 16777216 * k)
    omega


theorem ray4319 (k : ℕ) : stock (122082739858 + 260919263232 * k) = 2^30 * (122082739858 + 260919263232 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_217_0 unit_replace729_509_0 (61326,131072) (112,243) (by decide +kernel) k

end CollatzConjecture.Row314Exact30ComplementWallets
