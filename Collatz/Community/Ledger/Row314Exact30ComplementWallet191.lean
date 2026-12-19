import Collatz.Community.Ledger.Row314RegisteredCarryWallet
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Exact30ComplementWallets
open Row314RegisteredCarryCharts (FootEntry UsedEntry)
open Row314Shared54Coupons (priced)
open Row314DirectAffineCoupons (stock)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private def foot_b243_157_1 : FootEntry :=
  ⟨⟨1844146,1119744⟩, Row314FootRank.b243_157[1]'(by decide +kernel),
    ⟨Row314FootRank.b243_157, .b243_157, .of243_157, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_549_11 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_549[11]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_549, .breplace729_549, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_606_18 : FootEntry :=
  ⟨⟨6152626,3359232⟩, Row314FootRank.b729_606[18]'(by decide +kernel),
    ⟨Row314FootRank.b729_606, .b729_606, .of729_606, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_547_30 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_547[30]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_547, .breplace729_547, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b81_25_0 : FootEntry :=
  ⟨⟨489394,373248⟩, Row314FootRank.b81_25[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_25, .b81_25, .of81_25, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_44_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_44[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_44, .breplace729_44, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b2187_114_0 : FootEntry :=
  ⟨⟨10603954,10077696⟩, Row314FootRank.b2187_114[0]'(by decide +kernel),
    ⟨Row314FootRank.b2187_114, .b2187_114, .of2187_114, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_445_12 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_445[12]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_445, .breplace729_445, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_107_2 : FootEntry :=
  ⟨⟨1613746,1119744⟩, Row314FootRank.b243_107[2]'(by decide +kernel),
    ⟨Row314FootRank.b243_107, .b243_107, .of243_107, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_tickets243_161_0 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets243_161[0]'(by decide +kernel), ⟨Row314JointOwnOne.tickets243_161, .btickets243_161, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_179_0 : FootEntry :=
  ⟨⟨4185010,3359232⟩, Row314FootRank.b729_179[0]'(by decide +kernel),
    ⟨Row314FootRank.b729_179, .b729_179, .of729_179, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_168_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_168[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_168, .breplace243_168, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_168_10 : FootEntry :=
  ⟨⟨4134322,3359232⟩, Row314FootRank.b729_168[10]'(by decide +kernel),
    ⟨Row314FootRank.b729_168, .b729_168, .of729_168, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace2187_1351_11 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace2187_1351[11]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace2187_1351, .breplace2187_1351, List.getElem_mem (by decide +kernel)⟩⟩

theorem ray4584 (k : ℕ) : stock (228732462802 + 130459631616 * k) = 2^30 * (228732462802 + 130459631616 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_157_1 unit_replace729_549_11 (43087,24576) (0,1) (by decide +kernel) k

theorem ray4585 (k : ℕ) : stock (22747759570 + 154618822656 * k) = 2^30 * (22747759570 + 154618822656 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_606_18 unit_replace729_547_30 (17,128) (35,243) (by decide +kernel) k

theorem ray4586 (k : ℕ) : stock (304741473532210 + 316659348799488 * k) = (304741473532210 + 316659348799488 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(8072891 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b81_69,.of81_69,Row314FootRank.b81_69[6]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(8072891 + 8388608 * k)) % 14495514624 = 26880301522 % 14495514624
    omega
  · change (304741473532210 + 316659348799488 * k) = 42416434+37748736*(8072891 + 8388608 * k)
    omega


theorem ray4587 (k : ℕ) : stock (21770495892688690 + 22799473113563136 * k) = (21770495892688690 + 22799473113563136 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨526546,419904⟩,Row314JointCheap.book729_185,.of729_185,Row314JointCheap.book729_185[20]'(by decide +kernel), List.getElem_mem (by decide +kernel),(62577 + 65536 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_72,.of729_72,Row314FootRank.b729_72[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (526546+419904*(62577 + 65536 * k)) % 37748736 = 41487634 % 37748736
    omega
  · change (21770495892688690 + 22799473113563136 * k) = 436245663538+347892350976*(62577 + 65536 * k)
    omega


theorem ray4588 (k : ℕ) : stock (431472637808434 + 474989023199232 * k) = (431472637808434 + 474989023199232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(3810040 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_464,.of2187_464,Row314FootRank.b2187_464[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(3810040 + 4194304 * k)) % 2415919104 = 2928714130 % 2415919104
    omega
  · change (431472637808434 + 474989023199232 * k) = 55480114+113246208*(3810040 + 4194304 * k)
    omega


theorem ray4589 (k : ℕ) : stock (42314348565298 + 18786186952704 * k) = (42314348565298 + 18786186952704 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_10468,.b41472_10468Path,Row314JointInterior.b41472_10468[7]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (42314348565298 + 18786186952704 * k) % 18786186952704 = 42314348565298 % 18786186952704
  omega


theorem ray4590 (k : ℕ) : stock (474193220391730 + 474989023199232 * k) = (474193220391730 + 474989023199232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨517906,419904⟩,Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(16749106 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_189,.of243_189,Row314FootRank.b243_189[15]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (517906+419904*(16749106 + 16777216 * k)) % 9663676416 = 17188045714 % 9663676416
    omega
  · change (474193220391730 + 474989023199232 * k) = 34919218+28311552*(16749106 + 16777216 * k)
    omega


theorem ray4591 (k : ℕ) : stock (3502365577592626 + 20266198323167232 * k) = (3502365577592626 + 20266198323167232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨796114,419904⟩,Row314JointCheap.book729_653,.of729_653,Row314JointCheap.book729_653[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(181211 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_239,.of243_239,Row314FootRank.b243_239[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (796114+419904*(181211 + 1048576 * k)) % 603979776 = 1198527634 % 603979776
    omega
  · change (3502365577592626 + 20266198323167232 * k) = 36643553074+19327352832*(181211 + 1048576 * k)
    omega


theorem ray4592 (k : ℕ) : stock (17735682871090 + 39582418599936 * k) = (17735682871090 + 39582418599936 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(939669 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_642,.of729_642,Row314FootRank.b729_642[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(939669 + 2097152 * k)) % 3623878656 = 6816297682 % 3623878656
    omega
  · change (17735682871090 + 39582418599936 * k) = 24366898+18874368*(939669 + 2097152 * k)
    omega


theorem ray4593 (k : ℕ) : stock (27681587711794 + 39582418599936 * k) = (27681587711794 + 39582418599936 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1466622 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_597,.of729_597,Row314FootRank.b729_597[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(1466622 + 2097152 * k)) % 1207959552 = 2197533970 % 1207959552
    omega
  · change (27681587711794 + 39582418599936 * k) = 24366898+18874368*(1466622 + 2097152 * k)
    omega


theorem ray4594 (k : ℕ) : stock (80288311186 + 154618822656 * k) = 2^30 * (80288311186 + 154618822656 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_25_0 unit_replace729_44_0 (17014,32768) (41,81) (by decide +kernel) k

theorem ray4595 (k : ℕ) : stock (3386091250307890 + 5066549580791808 * k) = (3386091250307890 + 5066549580791808 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨470098,419904⟩,Row314JointCheap.book729_87,.of729_87,Row314JointCheap.book729_87[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(11212597 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_151,.of729_151,Row314FootRank.b729_151[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (470098+419904*(11212597 + 16777216 * k)) % 9663676416 = 11668062610 % 9663676416
    omega
  · change (3386091250307890 + 5066549580791808 * k) = 338088754+301989888*(11212597 + 16777216 * k)
    omega


theorem ray4596 (k : ℕ) : stock (20687292946 + 154618822656 * k) = 2^30 * (20687292946 + 154618822656 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b2187_114_0 unit_replace729_445_12 (1095,8192) (291,2187) (by decide +kernel) k

theorem ray4597 (k : ℕ) : stock (2260003442482 + 79164837199872 * k) = (2260003442482 + 79164837199872 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(119738 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_197,.of243_197,Row314FootRank.b243_197[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(119738 + 4194304 * k)) % 2415919104 = 4376544274 % 2415919104
    omega
  · change (2260003442482 + 79164837199872 * k) = 24366898+18874368*(119738 + 4194304 * k)
    omega


theorem ray4598 (k : ℕ) : stock (10962851562802 + 19791209299968 * k) = (10962851562802 + 19791209299968 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨463762,419904⟩,Row314JointCheap.book729_76,.of729_76,Row314JointCheap.book729_76[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2323330 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_197,.of243_197,Row314FootRank.b243_197[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (463762+419904*(2323330 + 4194304 * k)) % 2415919104 = 4376544274 % 2415919104
    omega
  · change (10962851562802 + 19791209299968 * k) = 5211442+4718592*(2323330 + 4194304 * k)
    omega


theorem ray4599 (k : ℕ) : stock (18767228050 + 231928233984 * k) = 2^30 * (18767228050 + 231928233984 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_107_2 unit_tickets243_161_0 (330,4096) (18,243) (by decide +kernel) k

theorem ray4600 (k : ℕ) : stock (125429554777906 + 237494511599616 * k) = (125429554777906 + 237494511599616 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨345682,419904⟩,Row314JointCheap.book729_600,.of729_600,Row314JointCheap.book729_600[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1107582 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_76,.of6561_76,Row314FootRank.b6561_76[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (345682+419904*(1107582 + 2097152 * k)) % 1207959552 = 1221989842 % 1207959552
    omega
  · change (125429554777906 + 237494511599616 * k) = 93228850+113246208*(1107582 + 2097152 * k)
    omega


theorem ray4601 (k : ℕ) : stock (125659838681498674 + 162129586585337856 * k) = (125659838681498674 + 162129586585337856 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨210898,139968⟩,Row314JointCheap.book243_123,.of243_123,Row314JointCheap.book243_123[14]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1625413 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_1705,.of2187_1705,Row314FootRank.b2187_1705[4]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (210898+139968*(1625413 + 2097152 * k)) % 3623878656 = 6449419666 % 3623878656
    omega
  · change (125659838681498674 + 162129586585337856 * k) = 116486620210+77309411328*(1625413 + 2097152 * k)
    omega


theorem ray4602 (k : ℕ) : stock (3735021823282 + 4947802324992 * k) = (3735021823282 + 4947802324992 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨427474,419904⟩,Row314JointCheap.book729_13,.of729_13,Row314JointCheap.book729_13[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(6183 + 8192 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b81_25,.of81_25,Row314FootRank.b81_25[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (427474+419904*(6183 + 8192 * k)) % 4718592 = 6186898 % 4718592
    omega
  · change (3735021823282 + 4947802324992 * k) = 614868274+603979776*(6183 + 8192 * k)
    omega


theorem ray4603 (k : ℕ) : stock (2354291462962 + 7421703487488 * k) = (2354291462962 + 7421703487488 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨237970,419904⟩,Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(83156 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b59049_14838,.of59049_14838,Row314FootRank.b59049_14838[12]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (237970+419904*(83156 + 262144 * k)) % 150994944 = 339932818 % 150994944
    omega
  · change (2354291462962 + 7421703487488 * k) = 16044850+28311552*(83156 + 262144 * k)
    omega


theorem ray4604 (k : ℕ) : stock (536084160500530 + 949978046398464 * k) = (536084160500530 + 949978046398464 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨377938,419904⟩,Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(18935173 + 33554432 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_93,.of729_93,Row314FootRank.b729_93[14]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (377938+419904*(18935173 + 33554432 * k)) % 57982058496 = 65395305874 % 57982058496
    omega
  · change (536084160500530 + 949978046398464 * k) = 25482034+28311552*(18935173 + 33554432 * k)
    omega


theorem ray4605 (k : ℕ) : stock (1789531377647410 + 10133099161583616 * k) = (1789531377647410 + 10133099161583616 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨547858,419904⟩,Row314JointCheap.book729_222,.of729_222,Row314JointCheap.book729_222[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(46294 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_222,.of243_222,Row314FootRank.b243_222[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (547858+419904*(46294 + 262144 * k)) % 452984832 = 867205522 % 452984832
    omega
  · change (1789531377647410 + 10133099161583616 * k) = 50433638194+38654705664*(46294 + 262144 * k)
    omega


theorem ray4606 (k : ℕ) : stock (19162123282 + 77309411328 * k) = 2^30 * (19162123282 + 77309411328 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_179_0 unit_replace243_168_0 (1014,4096) (179,729) (by decide +kernel) k

theorem ray4607 (k : ℕ) : stock (175411858834 + 220150628352 * k) = 2^30 * (175411858834 + 220150628352 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_168_10 unit_replace2187_1351_11 (6526,8192) (191,243) (by decide +kernel) k

end CollatzConjecture.Row314Exact30ComplementWallets
