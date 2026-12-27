import Collatz.Community.Ledger.Row314RegisteredCarryWallet
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Exact30ComplementWallets
open Row314RegisteredCarryCharts (FootEntry UsedEntry)
open Row314Shared54Coupons (priced)
open Row314DirectAffineCoupons (stock)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private def foot_b243_23_0 : FootEntry :=
  ⟨⟨1226674,1119744⟩, Row314FootRank.b243_23[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_23, .b243_23, .of243_23, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_145_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_145[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_145, .breplace243_145, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_206_0 : FootEntry :=
  ⟨⟨2069938,1119744⟩, Row314FootRank.b243_206[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_206, .b243_206, .of243_206, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_492_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_492[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_492, .breplace729_492, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_212_29 : FootEntry :=
  ⟨⟨2097586,1119744⟩, Row314FootRank.b243_212[29]'(by decide +kernel),
    ⟨Row314FootRank.b243_212, .b243_212, .of243_212, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_tickets243_229_0 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets243_229[0]'(by decide +kernel), ⟨Row314JointOwnOne.tickets243_229, .btickets243_229, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_172_0 : FootEntry :=
  ⟨⟨1913266,1119744⟩, Row314FootRank.b243_172[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_172, .b243_172, .of243_172, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_40_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_40[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_40, .breplace729_40, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b81_19_0 : FootEntry :=
  ⟨⟨461746,373248⟩, Row314FootRank.b81_19[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_19, .b81_19, .of81_19, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_629_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_629[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_629, .breplace729_629, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b81_64_0 : FootEntry :=
  ⟨⟨669106,373248⟩, Row314FootRank.b81_64[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_64, .b81_64, .of81_64, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace2187_2065_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace2187_2065[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace2187_2065, .breplace2187_2065, List.getElem_mem (by decide +kernel)⟩⟩

theorem ray456 (k : ℕ) : stock (125729468434 + 154618822656 * k) = 2^30 * (125729468434 + 154618822656 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_23_0 unit_replace243_145_0 (53290,65536) (195,243) (by decide +kernel) k

theorem ray457 (k : ℕ) : stock (115821130258 + 154618822656 * k) = 2^30 * (115821130258 + 154618822656 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_206_0 unit_replace729_492_0 (12271,16384) (58,81) (by decide +kernel) k

theorem ray458 (k : ℕ) : stock (210707730911026 + 316659348799488 * k) = (210707730911026 + 316659348799488 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(11163696 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_60,.of729_60,Row314FootRank.b729_60[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(11163696 + 16777216 * k)) % 9663676416 = 10461761938 % 9663676416
    omega
  · change (210707730911026 + 316659348799488 * k) = 24366898+18874368*(11163696 + 16777216 * k)
    omega


theorem ray459 (k : ℕ) : stock (11358664786 + 21743271936 * k) = 2^30 * (11358664786 + 21743271936 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_212_29 unit_tickets243_229_0 (1068,2048) (125,243) (by decide +kernel) k

theorem ray460 (k : ℕ) : stock (244701838365490 + 316659348799488 * k) = (244701838365490 + 316659348799488 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨470098,419904⟩,Row314JointCheap.book729_87,.of729_87,Row314JointCheap.book729_87[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(810297 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_83,.of243_83,Row314FootRank.b243_83[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (470098+419904*(810297 + 1048576 * k)) % 603979776 = 810787474 % 603979776
    omega
  · change (244701838365490 + 316659348799488 * k) = 338088754+301989888*(810297 + 1048576 * k)
    omega


theorem ray461 (k : ℕ) : stock (12355421842 + 32614907904 * k) = 2^30 * (12355421842 + 32614907904 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_172_0 unit_replace729_40_0 (6205,16384) (91,243) (by decide +kernel) k

theorem ray462 (k : ℕ) : stock (19381753428274 + 39582418599936 * k) = (19381753428274 + 39582418599936 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(513440 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_2097,.of2187_2097,Row314FootRank.b2187_2097[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(513440 + 1048576 * k)) % 603979776 = 1183161106 % 603979776
    omega
  · change (19381753428274 + 39582418599936 * k) = 42416434+37748736*(513440 + 1048576 * k)
    omega


theorem ray463 (k : ℕ) : stock (152177182354 + 173946175488 * k) = 2^30 * (152177182354 + 173946175488 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_19_0 unit_replace729_629_0 (229336,262144) (69,81) (by decide +kernel) k

theorem ray464 (k : ℕ) : stock (8847286950223666 + 60798594969501696 * k) = (8847286950223666 + 60798594969501696 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨458578,419904⟩,Row314JointCheap.book729_67,.of729_67,Row314JointCheap.book729_67[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2441385 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_60,.of729_60,Row314FootRank.b729_60[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (458578+419904*(2441385 + 16777216 * k)) % 9663676416 = 10461761938 % 9663676416
    omega
  · change (8847286950223666 + 60798594969501696 * k) = 3957645106+3623878656*(2441385 + 16777216 * k)
    omega


theorem ray465 (k : ℕ) : stock (4485271730482 + 19791209299968 * k) = (4485271730482 + 19791209299968 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(118818 + 524288 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_155,.of729_155,Row314FootRank.b729_155[11]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(118818 + 524288 * k)) % 301989888 = 366283666 % 301989888
    omega
  · change (4485271730482 + 19791209299968 * k) = 42416434+37748736*(118818 + 524288 * k)
    omega


theorem ray466 (k : ℕ) : stock (934821765794098 + 949978046398464 * k) = (934821765794098 + 949978046398464 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨546706,419904⟩,Row314JointCheap.book729_220,.of729_220,Row314JointCheap.book729_220[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),(8060 + 8192 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_269,.of729_269,Row314FootRank.b729_269[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (546706+419904*(8060 + 8192 * k)) % 4718592 = 6461074 % 4718592
    omega
  · change (934821765794098 + 949978046398464 * k) = 150982838578+115964116992*(8060 + 8192 * k)
    omega


theorem ray467 (k : ℕ) : stock (10382316834610 + 474989023199232 * k) = (10382316834610 + 474989023199232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨485650,419904⟩,Row314JointCheap.book729_114,.of729_114,Row314JointCheap.book729_114[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(91678 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_6131,.of6561_6131,Row314FootRank.b6561_6131[23]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (485650+419904*(91678 + 4194304 * k)) % 2415919104 = 4673577106 % 2415919104
    omega
  · change (10382316834610 + 474989023199232 * k) = 130977586+113246208*(91678 + 4194304 * k)
    omega


theorem ray468 (k : ℕ) : stock (621328170034 + 1236950581248 * k) = (621328170034 + 1236950581248 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨546706,419904⟩,Row314JointCheap.book729_220,.of729_220,Row314JointCheap.book729_220[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(65837 + 131072 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_132,.of729_132,Row314FootRank.b729_132[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (546706+419904*(65837 + 131072 * k)) % 75497472 = 89189074 % 75497472
    omega
  · change (621328170034 + 1236950581248 * k) = 12287026+9437184*(65837 + 131072 * k)
    omega


theorem ray469 (k : ℕ) : stock (42317104075570 + 118747255799808 * k) = (42317104075570 + 118747255799808 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨377938,419904⟩,Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1494693 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_5173,.of6561_5173,Row314FootRank.b6561_5173[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (377938+419904*(1494693 + 4194304 * k)) % 2415919104 = 4320818578 % 2415919104
    omega
  · change (42317104075570 + 118747255799808 * k) = 25482034+28311552*(1494693 + 4194304 * k)
    omega


theorem ray470 (k : ℕ) : stock (24659747545906 + 79164837199872 * k) = (24659747545906 + 79164837199872 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(5226080 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_60,.of729_60,Row314FootRank.b729_60[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(5226080 + 16777216 * k)) % 9663676416 = 10461761938 % 9663676416
    omega
  · change (24659747545906 + 79164837199872 * k) = 8266546+4718592*(5226080 + 16777216 * k)
    omega


theorem ray471 (k : ℕ) : stock (14160812626738 + 118747255799808 * k) = (14160812626738 + 118747255799808 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨377938,419904⟩,Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(500177 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_6131,.of6561_6131,Row314FootRank.b6561_6131[23]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (377938+419904*(500177 + 4194304 * k)) % 2415919104 = 4673577106 % 2415919104
    omega
  · change (14160812626738 + 118747255799808 * k) = 25482034+28311552*(500177 + 4194304 * k)
    omega


theorem ray472 (k : ℕ) : stock (2317024023346 + 3710851743744 * k) = (2317024023346 + 3710851743744 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨517906,419904⟩,Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(81839 + 131072 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_132,.of729_132,Row314FootRank.b729_132[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (517906+419904*(81839 + 131072 * k)) % 75497472 = 89189074 % 75497472
    omega
  · change (2317024023346 + 3710851743744 * k) = 34919218+28311552*(81839 + 131072 * k)
    omega


theorem ray473 (k : ℕ) : stock (162758886706 + 309237645312 * k) = (162758886706 + 309237645312 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨463762,419904⟩,Row314JointCheap.book729_76,.of729_76,Row314JointCheap.book729_76[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(34492 + 65536 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_51,.of243_51,Row314FootRank.b243_51[2]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (463762+419904*(34492 + 65536 * k)) % 1019215872 = 1233986194 % 1019215872
    omega
  · change (162758886706 + 309237645312 * k) = 5211442+4718592*(34492 + 65536 * k)
    omega


theorem ray474 (k : ℕ) : stock (5470347680059186 + 11399736556781568 * k) = (5470347680059186 + 11399736556781568 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨526546,419904⟩,Row314JointCheap.book729_185,.of729_185,Row314JointCheap.book729_185[20]'(by decide +kernel), List.getElem_mem (by decide +kernel),(15723 + 32768 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_211,.of243_211,Row314FootRank.b243_211[2]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (526546+419904*(15723 + 32768 * k)) % 169869312 = 317512594 % 169869312
    omega
  · change (5470347680059186 + 11399736556781568 * k) = 436245663538+347892350976*(15723 + 32768 * k)
    omega


theorem ray475 (k : ℕ) : stock (9338586418 + 309237645312 * k) = (9338586418 + 309237645312 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨463762,419904⟩,Row314JointCheap.book729_76,.of729_76,Row314JointCheap.book729_76[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1978 + 65536 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_325,.of729_325,Row314FootRank.b729_325[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (463762+419904*(1978 + 65536 * k)) % 339738624 = 491295250 % 339738624
    omega
  · change (9338586418 + 309237645312 * k) = 5211442+4718592*(1978 + 65536 * k)
    omega


theorem ray476 (k : ℕ) : stock (32021815808818 + 59373627899904 * k) = (32021815808818 + 59373627899904 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨517906,419904⟩,Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1131050 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_41,.of243_41,Row314FootRank.b243_41[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (517906+419904*(1131050 + 2097152 * k)) % 1207959552 = 1412792722 % 1207959552
    omega
  · change (32021815808818 + 59373627899904 * k) = 34919218+28311552*(1131050 + 2097152 * k)
    omega


theorem ray477 (k : ℕ) : stock (14480557714 + 21743271936 * k) = 2^30 * (14480557714 + 21743271936 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_64_0 unit_replace2187_2065_0 (21821,32768) (52,81) (by decide +kernel) k

theorem ray478 (k : ℕ) : stock (1219073725234 + 1855425871872 * k) = (1219073725234 + 1855425871872 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨517906,419904⟩,Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(43058 + 65536 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_480,.of729_480,Row314FootRank.b729_480[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (517906+419904*(43058 + 65536 * k)) % 113246208 = 187843474 % 113246208
    omega
  · change (1219073725234 + 1855425871872 * k) = 34919218+28311552*(43058 + 65536 * k)
    omega


theorem ray479 (k : ℕ) : stock (7386488584498 + 9895604649984 * k) = (7386488584498 + 9895604649984 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨471826,419904⟩,Row314JointCheap.book729_90,.of729_90,Row314JointCheap.book729_90[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(195674 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_112,.of243_112,Row314FootRank.b243_112[21]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (471826+419904*(195674 + 262144 * k)) % 1358954496 = 1986451858 % 1358954496
    omega
  · change (7386488584498 + 9895604649984 * k) = 42416434+37748736*(195674 + 262144 * k)
    omega


end CollatzConjecture.Row314Exact30ComplementWallets
