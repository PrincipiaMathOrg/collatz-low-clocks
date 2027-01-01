import Collatz.Community.Ledger.Row314RegisteredCarryWallet
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Exact30ComplementWallets
open Row314RegisteredCarryCharts (FootEntry UsedEntry)
open Row314Shared54Coupons (priced)
open Row314DirectAffineCoupons (stock)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private def foot_b729_249_10 : FootEntry :=
  ⟨⟨4507570,3359232⟩, Row314FootRank.b729_249[10]'(by decide +kernel),
    ⟨Row314FootRank.b729_249, .b729_249, .of729_249, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace2187_1437_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace2187_1437[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace2187_1437, .breplace2187_1437, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_107_2 : FootEntry :=
  ⟨⟨1613746,1119744⟩, Row314FootRank.b243_107[2]'(by decide +kernel),
    ⟨Row314FootRank.b243_107, .b243_107, .of243_107, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_227_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_227[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_227, .breplace729_227, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b19683_19455_7 : FootEntry :=
  ⟨⟨180348850,90699264⟩, Row314FootRank.b19683_19455[7]'(by decide +kernel),
    ⟨Row314FootRank.b19683_19455, .b19683_19455, .of19683_19455, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_126_12 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_126[12]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_126, .breplace243_126, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b81_25_0 : FootEntry :=
  ⟨⟨489394,373248⟩, Row314FootRank.b81_25[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_25, .b81_25, .of81_25, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_458_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_458[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_458, .breplace729_458, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_3_16 : FootEntry :=
  ⟨⟨1134514,1119744⟩, Row314FootRank.b243_3[16]'(by decide +kernel),
    ⟨Row314FootRank.b243_3, .b243_3, .of243_3, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_tickets243_68_0 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets243_68[0]'(by decide +kernel), ⟨Row314JointOwnOne.tickets243_68, .btickets243_68, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b27_13_23 : FootEntry :=
  ⟨⟨185266,124416⟩, Row314FootRank.b27_13[23]'(by decide +kernel),
    ⟨Row314FootRank.b27_13, .b27_13, .of27_13, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_70_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_70[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_70, .breplace729_70, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_212_29 : FootEntry :=
  ⟨⟨2097586,1119744⟩, Row314FootRank.b243_212[29]'(by decide +kernel),
    ⟨Row314FootRank.b243_212, .b243_212, .of243_212, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_95_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_95[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_95, .breplace729_95, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b2187_1572_9 : FootEntry :=
  ⟨⟨17322418,10077696⟩, Row314FootRank.b2187_1572[9]'(by decide +kernel),
    ⟨Row314FootRank.b2187_1572, .b2187_1572, .of2187_1572, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_tickets81_24_0 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets81_24[0]'(by decide +kernel), ⟨Row314JointOwnOne.tickets81_24, .btickets81_24, List.getElem_mem (by decide +kernel)⟩⟩

theorem ray4992 (k : ℕ) : stock (108310826386 + 220150628352 * k) = 2^30 * (108310826386 + 220150628352 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_249_10 unit_replace2187_1437_0 (4029,8192) (357,729) (by decide +kernel) k

theorem ray4993 (k : ℕ) : stock (861362945074 + 158329674399744 * k) = (861362945074 + 158329674399744 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨546706,419904⟩,Row314JointCheap.book729_220,.of729_220,Row314JointCheap.book729_220[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(91272 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_704,.of729_704,Row314FootRank.b729_704[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (546706+419904*(91272 + 16777216 * k)) % 9663676416 = 18998671762 % 9663676416
    omega
  · change (861362945074 + 158329674399744 * k) = 12287026+9437184*(91272 + 16777216 * k)
    omega


theorem ray4994 (k : ℕ) : stock (148571650939186 + 158329674399744 * k) = (148571650939186 + 158329674399744 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨5892562,3779136⟩,Row314JointCheap.book6561_3669,.of6561_3669,Row314JointCheap.book6561_3669[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(3842 + 4096 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_155,.of729_155,Row314FootRank.b729_155[10]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (5892562+3779136*(3842 + 4096 * k)) % 7077888 = 8584786 % 7077888
    omega
  · change (148571650939186 + 158329674399744 * k) = 60271778098+38654705664*(3842 + 4096 * k)
    omega


theorem ray4995 (k : ℕ) : stock (554396413759282 + 3799912185593856 * k) = (554396413759282 + 3799912185593856 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(4895496 + 33554432 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_785,.of2187_785,Row314FootRank.b2187_785[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(4895496 + 33554432 * k)) % 19327352832 = 26266510738 % 19327352832
    omega
  · change (554396413759282 + 3799912185593856 * k) = 55480114+113246208*(4895496 + 33554432 * k)
    omega


theorem ray4996 (k : ℕ) : stock (1270688914 + 1811939328 * k) = 2^30 * (1270688914 + 1811939328 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_107_2 unit_replace729_227_0 (21,32) (4,9) (by decide +kernel) k

theorem ray4997 (k : ℕ) : stock (1092424113635122 + 1266637395197952 * k) = (1092424113635122 + 1266637395197952 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨495442,419904⟩,Row314JointCheap.book729_131,.of729_131,Row314JointCheap.book729_131[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(56521 + 65536 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_178,.of243_178,Row314FootRank.b243_178[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (495442+419904*(56521 + 65536 * k)) % 37748736 = 65431954 % 37748736
    omega
  · change (1092424113635122 + 1266637395197952 * k) = 22804217650+19327352832*(56521 + 65536 * k)
    omega


theorem ray4998 (k : ℕ) : stock (3390815130418 + 7421703487488 * k) = (3390815130418 + 7421703487488 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨377938,419904⟩,Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(119767 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_5,.of729_5,Row314FootRank.b729_5[12]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (377938+419904*(119767 + 262144 * k)) % 1358954496 = 1368658450 % 1358954496
    omega
  · change (3390815130418 + 7421703487488 * k) = 25482034+28311552*(119767 + 262144 * k)
    omega


theorem ray4999 (k : ℕ) : stock (228130160956210 + 474989023199232 * k) = (228130160956210 + 474989023199232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨517906,419904⟩,Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(8057846 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_93,.of729_93,Row314FootRank.b729_93[17]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (517906+419904*(8057846 + 16777216 * k)) % 9663676416 = 10899215506 % 9663676416
    omega
  · change (228130160956210 + 474989023199232 * k) = 34919218+28311552*(8057846 + 16777216 * k)
    omega


theorem ray5000 (k : ℕ) : stock (44809086882610 + 237494511599616 * k) = (44809086882610 + 237494511599616 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨377938,419904⟩,Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1582713 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_396,.of729_396,Row314FootRank.b729_396[9]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (377938+419904*(1582713 + 8388608 * k)) % 4831838208 = 7457901202 % 4831838208
    omega
  · change (44809086882610 + 237494511599616 * k) = 25482034+28311552*(1582713 + 8388608 * k)
    omega


theorem ray5001 (k : ℕ) : stock (1826065611767602 + 5066549580791808 * k) = (1826065611767602 + 5066549580791808 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨796114,419904⟩,Row314JointCheap.book729_653,.of729_653,Row314JointCheap.book729_653[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(94479 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_141,.of729_141,Row314FootRank.b729_141[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (796114+419904*(94479 + 262144 * k)) % 1358954496 = 1622180242 % 1358954496
    omega
  · change (1826065611767602 + 5066549580791808 * k) = 36643553074+19327352832*(94479 + 262144 * k)
    omega


theorem ray5002 (k : ℕ) : stock (2139124323575602 + 10133099161583616 * k) = (2139124323575602 + 10133099161583616 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨545554,419904⟩,Row314JointCheap.book729_218,.of729_218,Row314JointCheap.book729_218[17]'(by decide +kernel), List.getElem_mem (by decide +kernel),(55338 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_217,.of243_217,Row314FootRank.b243_217[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (545554+419904*(55338 + 262144 * k)) % 150994944 = 285961618 % 150994944
    omega
  · change (2139124323575602 + 10133099161583616 * k) = 50221541170+38654705664*(55338 + 262144 * k)
    omega


theorem ray5003 (k : ℕ) : stock (57376331218 + 154618822656 * k) = 2^30 * (57376331218 + 154618822656 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b19683_19455_7 unit_replace243_126_12 (378,1024) (269,729) (by decide +kernel) k

theorem ray5004 (k : ℕ) : stock (66160439625793330 + 162129586585337856 * k) = (66160439625793330 + 162129586585337856 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨547858,419904⟩,Row314JointCheap.book729_222,.of729_222,Row314JointCheap.book729_222[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1711574 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_39,.of243_39,Row314FootRank.b243_39[25]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (547858+419904*(1711574 + 4194304 * k)) % 7247757312 = 8417100178 % 7247757312
    omega
  · change (66160439625793330 + 162129586585337856 * k) = 50433638194+38654705664*(1711574 + 4194304 * k)
    omega


theorem ray5005 (k : ℕ) : stock (92825610130 + 154618822656 * k) = 2^30 * (92825610130 + 154618822656 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b81_25_0 unit_replace729_458_0 (19671,32768) (46,81) (by decide +kernel) k

theorem ray5006 (k : ℕ) : stock (2673147257650 + 19791209299968 * k) = (2673147257650 + 19791209299968 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(566512 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b6561_3045,.of6561_3045,Row314FootRank.b6561_3045[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(566512 + 4194304 * k)) % 2415919104 = 3537237394 % 2415919104
    omega
  · change (2673147257650 + 19791209299968 * k) = 8266546+4718592*(566512 + 4194304 * k)
    omega


theorem ray5007 (k : ℕ) : stock (454740021595954 + 633318697598976 * k) = (454740021595954 + 633318697598976 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(24092992 + 33554432 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_966,.of2187_966,Row314FootRank.b2187_966[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(24092992 + 33554432 * k)) % 19327352832 = 27866076562 % 19327352832
    omega
  · change (454740021595954 + 633318697598976 * k) = 24366898+18874368*(24092992 + 33554432 * k)
    omega


theorem ray5008 (k : ℕ) : stock (1594633618 + 73383542784 * k) = 2^30 * (1594633618 + 73383542784 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_3_16 unit_tickets243_68_0 (177,8192) (4,243) (by decide +kernel) k

theorem ray5009 (k : ℕ) : stock (37498547602 + 77309411328 * k) = 2^30 * (37498547602 + 77309411328 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b27_13_23 unit_replace729_70_0 (3972,8192) (12,27) (by decide +kernel) k

theorem ray5010 (k : ℕ) : stock (18081182938249522 + 81064793292668928 * k) = (18081182938249522 + 81064793292668928 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨40371346,34012224⟩,Row314JointCheap.book59049_11040,.of59049_11040,Row314JointCheap.book59049_11040[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(58469 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_157,.of243_157,Row314FootRank.b243_157[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (40371346+34012224*(58469 + 262144 * k)) % 150994944 = 248678866 % 150994944
    omega
  · change (18081182938249522 + 81064793292668928 * k) = 367054502194+309237645312*(58469 + 262144 * k)
    omega


theorem ray5011 (k : ℕ) : stock (2066486542810930 + 7599824371187712 * k) = (2066486542810930 + 7599824371187712 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨545554,419904⟩,Row314JointCheap.book729_218,.of729_218,Row314JointCheap.book729_218[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1140482 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_490,.of2187_490,Row314FootRank.b2187_490[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (545554+419904*(1140482 + 4194304 * k)) % 2415919104 = 2957435794 % 2415919104
    omega
  · change (2066486542810930 + 7599824371187712 * k) = 2354134834+1811939328*(1140482 + 4194304 * k)
    omega


theorem ray5012 (k : ℕ) : stock (32422459474 + 43486543872 * k) = 2^30 * (32422459474 + 43486543872 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_212_29 unit_replace729_95_0 (3052,4096) (19,27) (by decide +kernel) k

theorem ray5013 (k : ℕ) : stock (36740771218 + 82556485632 * k) = 2^30 * (36740771218 + 82556485632 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b2187_1572_9 unit_tickets81_24_0 (454,1024) (972,2187) (by decide +kernel) k

theorem ray5014 (k : ℕ) : stock (285427619472178 + 316659348799488 * k) = (285427619472178 + 316659348799488 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(60489996 + 67108864 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_24,.of243_24,Row314FootRank.b243_24[12]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(60489996 + 67108864 * k)) % 38654705664 = 42505100434 % 38654705664
    omega
  · change (285427619472178 + 316659348799488 * k) = 8266546+4718592*(60489996 + 67108864 * k)
    omega


theorem ray5015 (k : ℕ) : stock (200829502756675378 + 243194379878006784 * k) = (200829502756675378 + 243194379878006784 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨447634,419904⟩,Row314JointCheap.book729_48,.of729_48,Row314JointCheap.book729_48[7]'(by decide +kernel), List.getElem_mem (by decide +kernel),(3463648 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_15,.of2187_15,Row314FootRank.b2187_15[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (447634+419904*(3463648 + 4194304 * k)) % 2415919104 = 2432715922 % 2415919104
    omega
  · change (200829502756675378 + 243194379878006784 * k) = 61811121970+57982058496*(3463648 + 4194304 * k)
    omega


end CollatzConjecture.Row314Exact30ComplementWallets
