import Collatz.Community.Ledger.Row314RegisteredCarryWallet
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Exact30ComplementWallets
open Row314RegisteredCarryCharts (FootEntry UsedEntry)
open Row314Shared54Coupons (priced)
open Row314DirectAffineCoupons (stock)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private def foot_b243_89_7 : FootEntry :=
  ⟨⟨1530802,1119744⟩, Row314FootRank.b243_89[7]'(by decide +kernel),
    ⟨Row314FootRank.b243_89, .b243_89, .of243_89, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_67_27 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_67[27]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_67, .breplace243_67, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b243_172_0 : FootEntry :=
  ⟨⟨1913266,1119744⟩, Row314FootRank.b243_172[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_172, .b243_172, .of243_172, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_676_6 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_676[6]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_676, .breplace729_676, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_655_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_655[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_655, .breplace729_655, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_132_11 : FootEntry :=
  ⟨⟨3968434,3359232⟩, Row314FootRank.b729_132[11]'(by decide +kernel),
    ⟨Row314FootRank.b729_132, .b729_132, .of729_132, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_tickets81_24_0 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets81_24[0]'(by decide +kernel), ⟨Row314JointOwnOne.tickets81_24, .btickets81_24, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_8_17 : FootEntry :=
  ⟨⟨3397042,3359232⟩, Row314FootRank.b729_8[17]'(by decide +kernel),
    ⟨Row314FootRank.b729_8, .b729_8, .of729_8, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_713_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_713[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_713, .breplace729_713, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_626_17 : FootEntry :=
  ⟨⟨6244786,3359232⟩, Row314FootRank.b729_626[17]'(by decide +kernel),
    ⟨Row314FootRank.b729_626, .b729_626, .of729_626, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_462_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_462[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_462, .breplace729_462, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_249_10 : FootEntry :=
  ⟨⟨4507570,3359232⟩, Row314FootRank.b729_249[10]'(by decide +kernel),
    ⟨Row314FootRank.b729_249, .b729_249, .of729_249, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_547_31 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_547[31]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_547, .breplace729_547, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b6561_3234_0 : FootEntry :=
  ⟨⟨45136306,30233088⟩, Row314FootRank.b6561_3234[0]'(by decide +kernel),
    ⟨Row314FootRank.b6561_3234, .b6561_3234, .of6561_3234, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_706_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_706[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_706, .breplace729_706, List.getElem_mem (by decide +kernel)⟩⟩

private def foot_b729_637_6 : FootEntry :=
  ⟨⟨6295474,3359232⟩, Row314FootRank.b729_637[6]'(by decide +kernel),
    ⟨Row314FootRank.b729_637, .b729_637, .of729_637, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_170_7 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_170[7]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_170, .breplace243_170, List.getElem_mem (by decide +kernel)⟩⟩

theorem ray2232 (k : ℕ) : stock (166506340114 + 130459631616 * k) = 2^30 * (166506340114 + 130459631616 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_89_7 unit_replace243_67_27 (162,128) (0,1) (by decide +kernel) k

theorem ray2233 (k : ℕ) : stock (8416596219715378 + 30399297484750848 * k) = (8416596219715378 + 30399297484750848 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨458578,419904⟩,Row314JointCheap.book729_67,.of729_67,Row314JointCheap.book729_67[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(2322537 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_1830,.of2187_1830,Row314FootRank.b2187_1830[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (458578+419904*(2322537 + 8388608 * k)) % 4831838208 = 8875393426 % 4831838208
    omega
  · change (8416596219715378 + 30399297484750848 * k) = 3957645106+3623878656*(2322537 + 8388608 * k)
    omega


theorem ray2234 (k : ℕ) : stock (19093792402 + 260919263232 * k) = 2^30 * (19093792402 + 260919263232 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_172_0 unit_replace729_676_6 (9590,131072) (4,81) (by decide +kernel) k

theorem ray2235 (k : ℕ) : stock (15679370465074 + 474989023199232 * k) = (15679370465074 + 474989023199232 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨345682,419904⟩,Row314JointCheap.book729_600,.of729_600,Row314JointCheap.book729_600[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(138453 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_491,.of729_491,Row314FootRank.b729_491[21]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (345682+419904*(138453 + 4194304 * k)) % 21743271936 = 36394042258 % 21743271936
    omega
  · change (15679370465074 + 474989023199232 * k) = 93228850+113246208*(138453 + 4194304 * k)
    omega


theorem ray2236 (k : ℕ) : stock (49765820050 + 130459631616 * k) = 2^30 * (49765820050 + 130459631616 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b243_172_0 unit_replace729_655_0 (24998,65536) (28,81) (by decide +kernel) k

theorem ray2237 (k : ℕ) : stock (1809124217650 + 949978046398464 * k) = (1809124217650 + 949978046398464 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨237970,419904⟩,Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(63900 + 33554432 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_849,.of2187_849,Row314FootRank.b2187_849[15]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (237970+419904*(63900 + 33554432 * k)) % 19327352832 = 26832103570 % 19327352832
    omega
  · change (1809124217650 + 949978046398464 * k) = 16044850+28311552*(63900 + 33554432 * k)
    omega


theorem ray2238 (k : ℕ) : stock (40756307088178 + 118747255799808 * k) = (40756307088178 + 118747255799808 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨237970,419904⟩,Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1439564 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_293,.of729_293,Row314FootRank.b729_293[23]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (237970+419904*(1439564 + 4194304 * k)) % 7247757312 = 10162820242 % 7247757312
    omega
  · change (40756307088178 + 118747255799808 * k) = 16044850+28311552*(1439564 + 4194304 * k)
    omega


theorem ray2239 (k : ℕ) : stock (27228089746 + 27518828544 * k) = 2^30 * (27228089746 + 27518828544 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_132_11 unit_tickets81_24_0 (1012,1024) (720,729) (by decide +kernel) k

theorem ray2240 (k : ℕ) : stock (8909783027506 + 19791209299968 * k) = (8909783027506 + 19791209299968 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(472056 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_339,.of729_339,Row314FootRank.b729_339[2]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(472056 + 1048576 * k)) % 5435817984 = 7965115282 % 5435817984
    omega
  · change (8909783027506 + 19791209299968 * k) = 24366898+18874368*(472056 + 1048576 * k)
    omega


theorem ray2241 (k : ℕ) : stock (590055634 + 1451188224 * k) = 2^30 * (590055634 + 1451188224 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_8_17 unit_replace729_713_0 (12,32) (9,27) (by decide +kernel) k

theorem ray2242 (k : ℕ) : stock (11270890966834 + 19791209299968 * k) = (11270890966834 + 19791209299968 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(597152 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_844,.of2187_844,Row314FootRank.b2187_844[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(597152 + 1048576 * k)) % 1811939328 = 2511367570 % 1811939328
    omega
  · change (11270890966834 + 19791209299968 * k) = 24366898+18874368*(597152 + 1048576 * k)
    omega


theorem ray2243 (k : ℕ) : stock (450901006257970 + 1899956092796928 * k) = (450901006257970 + 1899956092796928 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨485650,419904⟩,Row314JointCheap.book729_114,.of729_114,Row314JointCheap.book729_114[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(3981598 + 16777216 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_297,.of729_297,Row314FootRank.b729_297[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (485650+419904*(3981598 + 16777216 * k)) % 260919263232 = 367293096082 % 260919263232
    omega
  · change (450901006257970 + 1899956092796928 * k) = 130977586+113246208*(3981598 + 16777216 * k)
    omega


theorem ray2244 (k : ℕ) : stock (916626036657970 + 949978046398464 * k) = (916626036657970 + 949978046398464 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨485650,419904⟩,Row314JointCheap.book729_114,.of729_114,Row314JointCheap.book729_114[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(8094098 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_888,.of2187_888,Row314FootRank.b2187_888[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (485650+419904*(8094098 + 8388608 * k)) % 4831838208 = 6794190226 % 4831838208
    omega
  · change (916626036657970 + 949978046398464 * k) = 130977586+113246208*(8094098 + 8388608 * k)
    omega


theorem ray2245 (k : ℕ) : stock (28223849419570 + 29686813949952 * k) = (28223849419570 + 29686813949952 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨517906,419904⟩,Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(996901 + 1048576 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_18,.of2187_18,Row314FootRank.b2187_18[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (517906+419904*(996901 + 1048576 * k)) % 5435817984 = 5481068626 % 5435817984
    omega
  · change (28223849419570 + 29686813949952 * k) = 34919218+28311552*(996901 + 1048576 * k)
    omega


theorem ray2246 (k : ℕ) : stock (2146119058 + 13759414272 * k) = 2^30 * (2146119058 + 13759414272 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_626_17 unit_replace729_462_0 (78,512) (11,81) (by decide +kernel) k

theorem ray2247 (k : ℕ) : stock (80442637714 + 110075314176 * k) = 2^30 * (80442637714 + 110075314176 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_249_10 unit_replace729_547_31 (2992,4096) (532,729) (by decide +kernel) k

theorem ray2248 (k : ℕ) : stock (1188234694450 + 1855425871872 * k) = (1188234694450 + 1855425871872 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(10492 + 16384 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_212,.of243_212,Row314FootRank.b243_212[19]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(10492 + 16384 * k)) % 84934656 = 159105682 % 84934656
    omega
  · change (1188234694450 + 1855425871872 * k) = 55480114+113246208*(10492 + 16384 * k)
    omega


theorem ray2249 (k : ℕ) : stock (108149595922 + 154618822656 * k) = 2^30 * (108149595922 + 154618822656 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b6561_3234_0 unit_replace729_706_0 (1431,2048) (168,243) (by decide +kernel) k

theorem ray2250 (k : ℕ) : stock (35077134237490 + 39582418599936 * k) = (35077134237490 + 39582418599936 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨796114,419904⟩,Row314JointCheap.book729_653,.of729_653,Row314JointCheap.book729_653[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1813 + 2048 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_747,.of2187_747,Row314FootRank.b2187_747[19]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (796114+419904*(1813 + 2048 * k)) % 3538944 = 4748050 % 3538944
    omega
  · change (35077134237490 + 39582418599936 * k) = 36643553074+19327352832*(1813 + 2048 * k)
    omega


theorem ray2251 (k : ℕ) : stock (1138931041489714 + 1266637395197952 * k) = (1138931041489714 + 1266637395197952 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨470098,419904⟩,Row314JointCheap.book729_87,.of729_87,Row314JointCheap.book729_87[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(3771420 + 4194304 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b19683_9840,.of19683_9840,Row314FootRank.b19683_9840[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (470098+419904*(3771420 + 4194304 * k)) % 2415919104 = 3623719762 % 2415919104
    omega
  · change (1138931041489714 + 1266637395197952 * k) = 338088754+301989888*(3771420 + 4194304 * k)
    omega


theorem ray2252 (k : ℕ) : stock (2586790219235122 + 5066549580791808 * k) = (2586790219235122 + 5066549580791808 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨796114,419904⟩,Row314JointCheap.book729_653,.of729_653,Row314JointCheap.book729_653[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(133839 + 262144 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_16,.of243_16,Row314FootRank.b243_16[20]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (796114+419904*(133839 + 262144 * k)) % 452984832 = 483193234 % 452984832
    omega
  · change (2586790219235122 + 5066549580791808 * k) = 36643553074+19327352832*(133839 + 262144 * k)
    omega


theorem ray2253 (k : ℕ) : stock (106083766102546738 + 648518346341351424 * k) = (106083766102546738 + 648518346341351424 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨14828626,11337408⟩,Row314JointCheap.book19683_6061,.of19683_6061,Row314JointCheap.book19683_6061[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1372196 + 8388608 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b2187_1572,.of2187_1572,Row314FootRank.b2187_1572[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (14828626+11337408*(1372196 + 8388608 * k)) % 4831838208 = 8305383250 % 4831838208
    omega
  · change (106083766102546738 + 648518346341351424 * k) = 101115910450+77309411328*(1372196 + 8388608 * k)
    omega


theorem ray2254 (k : ℕ) : stock (5647993021234 + 9895604649984 * k) = (5647993021234 + 9895604649984 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(1196964 + 2097152 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b19683_4554,.of19683_4554,Row314FootRank.b19683_4554[5]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(1196964 + 2097152 * k)) % 10871635968 = 13387088530 % 10871635968
    omega
  · change (5647993021234 + 9895604649984 * k) = 8266546+4718592*(1196964 + 2097152 * k)
    omega


theorem ray2255 (k : ℕ) : stock (90510620050 + 73383542784 * k) = 2^30 * (90510620050 + 73383542784 * k) :=
  Row314RegisteredCarryWallet.original_price foot_b729_637_6 unit_replace243_170_7 (156,128) (2,3) (by decide +kernel) k

end CollatzConjecture.Row314Exact30ComplementWallets
