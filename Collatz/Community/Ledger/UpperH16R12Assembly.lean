import Collatz.Community.Ledger.UpperH16R12TreeSeg0
import Collatz.Community.Ledger.UpperH16R12TreeSegGrp0
import Collatz.Community.Ledger.UpperH16R12TreeSegGrp39
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB0
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB1
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB10
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB11
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB12
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB13
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB14
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB15
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB16
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB17
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB18
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB19
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB2
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB20
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB21
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB22
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB23
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB3
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB4
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB5
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB6
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB7
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB8
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpB9
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpC0
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpC1
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpC10
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpC11
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpC12
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpC13
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpC14
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpC15
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpC2
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpC3
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpC4
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpC5
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpC6
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpC7
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpC8
import Collatz.Community.Ledger.UpperH16R12TreeSegGrpC9

namespace CollatzConjecture.UpperH16R12Assembly
open CollatzConjecture.UpperH16R12
open NativeUpperPathAPI (value upper)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000

theorem fk {H X Y : ℕ → Prop} {r h : ℕ} (r' : ℕ) (l : Result H X Y r (2^(h+1)))
    (u : Result H X Y r' (2^(h+1))) (e : r+2^h=r' := by norm_num) : Result H X Y r (2^h) := by
  subst e
  apply Row314BinaryJoin.fork
  · rwa [pow_succ, Nat.mul_comm] at l
  · rwa [pow_succ, Nat.mul_comm] at u

theorem graph_r12 {P H : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fund : ∀ x, H x → NativeUpperPathAPI.Wallet forms.toArray P x) :
    Result H (fun z => P (value buyer z)) (fun z => P (value (upper buyer) z)) 0 1 :=
  (fk (r:=0) (h:=0) 1
  (fk (r:=0) (h:=1) 2
  (fk (r:=0) (h:=2) 4
  (fk (r:=0) (h:=3) 8
  (NativeUpperPathAPI.sound inv fund seg_ok0)
  (fk (r:=8) (h:=4) 24
  (NativeUpperPathAPI.sound inv fund seg_ok1)
  (fk (r:=24) (h:=5) 56
  (fk (r:=24) (h:=6) 88
  (NativeUpperPathAPI.sound inv fund seg_okB0)
  (fk (r:=88) (h:=7) 216
  (fk (r:=88) (h:=8) 344
  (NativeUpperPathAPI.sound inv fund seg_okB1)
  (NativeUpperPathAPI.sound inv fund seg_okB2))
  (NativeUpperPathAPI.sound inv fund seg_okB3)))
  (fk (r:=56) (h:=6) 120
  (NativeUpperPathAPI.sound inv fund seg_okB4)
  (fk (r:=120) (h:=7) 248
  (NativeUpperPathAPI.sound inv fund seg_okB5)
  (fk (r:=248) (h:=8) 504
  (fk (r:=248) (h:=9) 760
  (NativeUpperPathAPI.sound inv fund seg_okB6)
  (fk (r:=760) (h:=10) 1784
  (fk (r:=760) (h:=11) 2808
  (fk (r:=760) (h:=12) 4856
  (fk (r:=760) (h:=13) 8952
  (fk (r:=760) (h:=14) 17144
  (fk (r:=760) (h:=15) 33528
  (NativeUpperPathAPI.sound inv fund seg_okB7)
  (fk (r:=33528) (h:=16) 99064
  (NativeUpperPathAPI.sound inv fund seg_okB8)
  (NativeUpperPathAPI.sound inv fund seg_okB9)))
  (fk (r:=17144) (h:=15) 49912
  (NativeUpperPathAPI.sound inv fund seg_okB10)
  (fk (r:=49912) (h:=16) 115448
  (NativeUpperPathAPI.sound inv fund seg_okB11)
  (NativeUpperPathAPI.sound inv fund seg_okB12))))
  (NativeUpperPathAPI.sound inv fund seg_okB13))
  (NativeUpperPathAPI.sound inv fund seg_okC16))
  (NativeUpperPathAPI.sound inv fund seg_okB14))
  (NativeUpperPathAPI.sound inv fund seg_okB15)))
  (NativeUpperPathAPI.sound inv fund seg_okB16)))))))
  (fk (r:=4) (h:=3) 12
  (fk (r:=4) (h:=4) 20
  (fk (r:=4) (h:=5) 36
  (NativeUpperPathAPI.sound inv fund seg_okB17)
  (fk (r:=36) (h:=6) 100
  (NativeUpperPathAPI.sound inv fund seg_okB18)
  (fk (r:=100) (h:=7) 228
  (fk (r:=100) (h:=8) 356
  (NativeUpperPathAPI.sound inv fund seg_okB19)
  (fk (r:=356) (h:=9) 868
  (NativeUpperPathAPI.sound inv fund seg_okB20)
  (fk (r:=868) (h:=10) 1892
  (NativeUpperPathAPI.sound inv fund seg_okB21)
  (NativeUpperPathAPI.sound inv fund seg_okB22))))
  (fk (r:=228) (h:=8) 484
  (fk (r:=228) (h:=9) 740
  (fk (r:=228) (h:=10) 1252
  (fk (r:=228) (h:=11) 2276
  (NativeUpperPathAPI.sound inv fund seg_okB23)
  (fk (r:=2276) (h:=12) 6372
  (fk (r:=2276) (h:=13) 10468
  (NativeUpperPathAPI.sound inv fund seg_okB24)
  (fk (r:=10468) (h:=14) 26852
  (fk (r:=10468) (h:=15) 43236
  (NativeUpperPathAPI.sound inv fund seg_okB25)
  (NativeUpperPathAPI.sound inv fund seg_okB26))
  (NativeUpperPathAPI.sound inv fund seg_okB27)))
  (NativeUpperPathAPI.sound inv fund seg_okC17)))
  (NativeUpperPathAPI.sound inv fund seg_okB28))
  (NativeUpperPathAPI.sound inv fund seg_okB29))
  (fk (r:=484) (h:=9) 996
  (fk (r:=484) (h:=10) 1508
  (NativeUpperPathAPI.sound inv fund seg_okB30)
  (NativeUpperPathAPI.sound inv fund seg_okB31))
  (fk (r:=996) (h:=10) 2020
  (NativeUpperPathAPI.sound inv fund seg_okB32)
  (NativeUpperPathAPI.sound inv fund seg_okB33)))))))
  (fk (r:=20) (h:=5) 52
  (NativeUpperPathAPI.sound inv fund seg_okB34)
  (fk (r:=52) (h:=6) 116
  (fk (r:=52) (h:=7) 180
  (NativeUpperPathAPI.sound inv fund seg_okB35)
  (NativeUpperPathAPI.sound inv fund seg_okB36))
  (NativeUpperPathAPI.sound inv fund seg_okB37))))
  (NativeUpperPathAPI.sound inv fund seg_okB38)))
  (fk (r:=2) (h:=2) 6
  (fk (r:=2) (h:=3) 10
  (NativeUpperPathAPI.sound inv fund seg_okB39)
  (NativeUpperPathAPI.sound inv fund seg_okB40))
  (fk (r:=6) (h:=3) 14
  (fk (r:=6) (h:=4) 22
  (fk (r:=6) (h:=5) 38
  (NativeUpperPathAPI.sound inv fund seg_okB41)
  (NativeUpperPathAPI.sound inv fund seg_okB42))
  (NativeUpperPathAPI.sound inv fund seg_okB43))
  (fk (r:=14) (h:=4) 30
  (fk (r:=14) (h:=5) 46
  (fk (r:=14) (h:=6) 78
  (NativeUpperPathAPI.sound inv fund seg_okB44)
  (fk (r:=78) (h:=7) 206
  (fk (r:=78) (h:=8) 334
  (NativeUpperPathAPI.sound inv fund seg_okB45)
  (fk (r:=334) (h:=9) 846
  (fk (r:=334) (h:=10) 1358
  (fk (r:=334) (h:=11) 2382
  (fk (r:=334) (h:=12) 4430
  (fk (r:=334) (h:=13) 8526
  (NativeUpperPathAPI.sound inv fund seg_okB46)
  (fk (r:=8526) (h:=14) 24910
  (NativeUpperPathAPI.sound inv fund seg_okB47)
  (fk (r:=24910) (h:=15) 57678
  (fk (r:=24910) (h:=16) 90446
  (fk (r:=24910) (h:=17) 155982
  (NativeUpperPathAPI.sound inv fund seg_okB48)
  (NativeUpperPathAPI.sound inv fund seg_okB49))
  (NativeUpperPathAPI.sound inv fund seg_okB50))
  (NativeUpperPathAPI.sound inv fund seg_okB51))))
  (NativeUpperPathAPI.sound inv fund seg_okC11))
  (NativeUpperPathAPI.sound inv fund seg_okB52))
  (fk (r:=1358) (h:=11) 3406
  (fk (r:=1358) (h:=12) 5454
  (fk (r:=1358) (h:=13) 9550
  (NativeUpperPathAPI.sound inv fund seg_okC23)
  (fk (r:=9550) (h:=14) 25934
  (NativeUpperPathAPI.sound inv fund seg_okB53)
  (NativeUpperPathAPI.sound inv fund seg_okB54)))
  (fk (r:=5454) (h:=13) 13646
  (fk (r:=5454) (h:=14) 21838
  (fk (r:=5454) (h:=15) 38222
  (fk (r:=5454) (h:=16) 70990
  (fk (r:=5454) (h:=17) 136526
  (fk (r:=5454) (h:=18) 267598
  (NativeUpperPathAPI.sound inv fund seg_okB55)
  (fk (r:=267598) (h:=19) 791886
  (NativeUpperPathAPI.sound inv fund seg_okB56)
  (fk (r:=791886) (h:=20) 1840462
  (NativeUpperPathAPI.sound inv fund seg_okB57)
  (NativeUpperPathAPI.sound inv fund seg_okB58))))
  (fk (r:=136526) (h:=18) 398670
  (NativeUpperPathAPI.sound inv fund seg_okB59)
  (NativeUpperPathAPI.sound inv fund seg_okB60)))
  (NativeUpperPathAPI.sound inv fund seg_okB61))
  (NativeUpperPathAPI.sound inv fund seg_okB62))
  (NativeUpperPathAPI.sound inv fund seg_okB63))
  (NativeUpperPathAPI.sound inv fund seg_okB64)))
  (NativeUpperPathAPI.sound inv fund seg_okC9)))
  (NativeUpperPathAPI.sound inv fund seg_okB65)))
  (NativeUpperPathAPI.sound inv fund seg_okB66)))
  (fk (r:=46) (h:=6) 110
  (fk (r:=46) (h:=7) 174
  (fk (r:=46) (h:=8) 302
  (fk (r:=46) (h:=9) 558
  (NativeUpperPathAPI.sound inv fund seg_okB67)
  (fk (r:=558) (h:=10) 1582
  (fk (r:=558) (h:=11) 2606
  (NativeUpperPathAPI.sound inv fund seg_okC5)
  (fk (r:=2606) (h:=12) 6702
  (fk (r:=2606) (h:=13) 10798
  (NativeUpperPathAPI.sound inv fund seg_okB68)
  (NativeUpperPathAPI.sound inv fund seg_okB69))
  (NativeUpperPathAPI.sound inv fund seg_okB70)))
  (NativeUpperPathAPI.sound inv fund seg_okB71)))
  (NativeUpperPathAPI.sound inv fund seg_okB72))
  (fk (r:=174) (h:=8) 430
  (fk (r:=174) (h:=9) 686
  (fk (r:=174) (h:=10) 1198
  (NativeUpperPathAPI.sound inv fund seg_okB73)
  (fk (r:=1198) (h:=11) 3246
  (fk (r:=1198) (h:=12) 5294
  (NativeUpperPathAPI.sound inv fund seg_okB74)
  (fk (r:=5294) (h:=13) 13486
  (NativeUpperPathAPI.sound inv fund seg_okB75)
  (fk (r:=13486) (h:=14) 29870
  (NativeUpperPathAPI.sound inv fund seg_okC26)
  (fk (r:=29870) (h:=15) 62638
  (NativeUpperPathAPI.sound inv fund seg_okB76)
  (fk (r:=62638) (h:=16) 128174
  (fk (r:=62638) (h:=17) 193710
  (fk (r:=62638) (h:=18) 324782
  (NativeUpperPathAPI.sound inv fund seg_okB77)
  (fk (r:=324782) (h:=19) 849070
  (fk (r:=324782) (h:=20) 1373358
  (fk (r:=324782) (h:=21) 2421934
  (NativeUpperPathAPI.sound inv fund seg_okB78)
  (fk (r:=2421934) (h:=22) 6616238
  (NativeUpperPathAPI.sound inv fund seg_okB79)
  (NativeUpperPathAPI.sound inv fund seg_okB80)))
  (NativeUpperPathAPI.sound inv fund seg_okB81))
  (NativeUpperPathAPI.sound inv fund seg_okB82)))
  (NativeUpperPathAPI.sound inv fund seg_okB83))
  (NativeUpperPathAPI.sound inv fund seg_okB84))))))
  (NativeUpperPathAPI.sound inv fund seg_okB85)))
  (NativeUpperPathAPI.sound inv fund seg_okB86))
  (NativeUpperPathAPI.sound inv fund seg_okB87)))
  (NativeUpperPathAPI.sound inv fund seg_okB88)))
  (fk (r:=30) (h:=5) 62
  (fk (r:=30) (h:=6) 94
  (fk (r:=30) (h:=7) 158
  (fk (r:=30) (h:=8) 286
  (fk (r:=30) (h:=9) 542
  (NativeUpperPathAPI.sound inv fund seg_okB89)
  (fk (r:=542) (h:=10) 1566
  (NativeUpperPathAPI.sound inv fund seg_okB90)
  (fk (r:=1566) (h:=11) 3614
  (fk (r:=1566) (h:=12) 5662
  (fk (r:=1566) (h:=13) 9758
  (NativeUpperPathAPI.sound inv fund seg_okB91)
  (fk (r:=9758) (h:=14) 26142
  (NativeUpperPathAPI.sound inv fund seg_okC25)
  (fk (r:=26142) (h:=15) 58910
  (fk (r:=26142) (h:=16) 91678
  (NativeUpperPathAPI.sound inv fund seg_okB92)
  (NativeUpperPathAPI.sound inv fund seg_okB93))
  (NativeUpperPathAPI.sound inv fund seg_okB94))))
  (fk (r:=5662) (h:=13) 13854
  (fk (r:=5662) (h:=14) 22046
  (fk (r:=5662) (h:=15) 38430
  (fk (r:=5662) (h:=16) 71198
  (NativeUpperPathAPI.sound inv fund seg_okB95)
  (fk (r:=71198) (h:=17) 202270
  (NativeUpperPathAPI.sound inv fund seg_okB96)
  (NativeUpperPathAPI.sound inv fund seg_okB97)))
  (NativeUpperPathAPI.sound inv fund seg_okB98))
  (NativeUpperPathAPI.sound inv fund seg_okB99))
  (NativeUpperPathAPI.sound inv fund seg_okB100)))
  (NativeUpperPathAPI.sound inv fund seg_okB101))))
  (NativeUpperPathAPI.sound inv fund seg_okB102))
  (fk (r:=158) (h:=8) 414
  (fk (r:=158) (h:=9) 670
  (fk (r:=158) (h:=10) 1182
  (fk (r:=158) (h:=11) 2206
  (NativeUpperPathAPI.sound inv fund seg_okB103)
  (fk (r:=2206) (h:=12) 6302
  (fk (r:=2206) (h:=13) 10398
  (NativeUpperPathAPI.sound inv fund seg_okB104)
  (NativeUpperPathAPI.sound inv fund seg_okB105))
  (NativeUpperPathAPI.sound inv fund seg_okB106)))
  (NativeUpperPathAPI.sound inv fund seg_okB107))
  (fk (r:=670) (h:=10) 1694
  (NativeUpperPathAPI.sound inv fund seg_okB108)
  (fk (r:=1694) (h:=11) 3742
  (NativeUpperPathAPI.sound inv fund seg_okB109)
  (fk (r:=3742) (h:=12) 7838
  (NativeUpperPathAPI.sound inv fund seg_okC10)
  (fk (r:=7838) (h:=13) 16030
  (NativeUpperPathAPI.sound inv fund seg_okB110)
  (fk (r:=16030) (h:=14) 32414
  (NativeUpperPathAPI.sound inv fund seg_okB111)
  (NativeUpperPathAPI.sound inv fund seg_okB112)))))))
  (NativeUpperPathAPI.sound inv fund seg_okB113)))
  (fk (r:=94) (h:=7) 222
  (fk (r:=94) (h:=8) 350
  (fk (r:=94) (h:=9) 606
  (NativeUpperPathAPI.sound inv fund seg_okB114)
  (NativeUpperPathAPI.sound inv fund seg_okB115))
  (NativeUpperPathAPI.sound inv fund seg_okB116))
  (fk (r:=222) (h:=8) 478
  (NativeUpperPathAPI.sound inv fund seg_okB117)
  (fk (r:=478) (h:=9) 990
  (fk (r:=478) (h:=10) 1502
  (NativeUpperPathAPI.sound inv fund seg_okB118)
  (fk (r:=1502) (h:=11) 3550
  (NativeUpperPathAPI.sound inv fund seg_okB119)
  (fk (r:=3550) (h:=12) 7646
  (NativeUpperPathAPI.sound inv fund seg_okB120)
  (fk (r:=7646) (h:=13) 15838
  (NativeUpperPathAPI.sound inv fund seg_okB121)
  (NativeUpperPathAPI.sound inv fund seg_okC44)))))
  (NativeUpperPathAPI.sound inv fund seg_okC41)))))
  (fk (r:=62) (h:=6) 126
  (fk (r:=62) (h:=7) 190
  (NativeUpperPathAPI.sound inv fund seg_okC32)
  (fk (r:=190) (h:=8) 446
  (NativeUpperPathAPI.sound inv fund seg_okC34)
  (fk (r:=446) (h:=9) 958
  (NativeUpperPathAPI.sound inv fund seg_okC31)
  (fk (r:=958) (h:=10) 1982
  (NativeUpperPathAPI.sound inv fund seg_okC48)
  (NativeUpperPathAPI.sound inv fund seg_okC35)))))
  (fk (r:=126) (h:=7) 254
  (fk (r:=126) (h:=8) 382
  (NativeUpperPathAPI.sound inv fund seg_okC4)
  (fk (r:=382) (h:=9) 894
  (fk (r:=382) (h:=10) 1406
  (NativeUpperPathAPI.sound inv fund seg_okC12)
  (NativeUpperPathAPI.sound inv fund seg_okC47))
  (NativeUpperPathAPI.sound inv fund seg_okC33)))
  (fk (r:=254) (h:=8) 510
  (NativeUpperPathAPI.sound inv fund seg_okC43)
  (fk (r:=510) (h:=9) 1022
  (NativeUpperPathAPI.sound inv fund seg_okC51)
  (fk (r:=1022) (h:=10) 2046
  (fk (r:=1022) (h:=11) 3070
  (fk (r:=1022) (h:=12) 5118
  (fk (r:=1022) (h:=13) 9214
  (NativeUpperPathAPI.sound inv fund seg_okC18)
  (fk (r:=9214) (h:=14) 25598
  (NativeUpperPathAPI.sound inv fund seg_okC46)
  (fk (r:=25598) (h:=15) 58366
  (fk (r:=25598) (h:=16) 91134
  (fk (r:=25598) (h:=17) 156670
  (fk (r:=25598) (h:=18) 287742
  (fk (r:=25598) (h:=19) 549886
  (NativeUpperPathAPI.sound inv fund seg_okC42)
  (NativeUpperPathAPI.sound inv fund seg_ok74))
  (NativeUpperPathAPI.sound inv fund seg_okC37))
  (NativeUpperPathAPI.sound inv fund seg_okC38))
  (NativeUpperPathAPI.sound inv fund seg_okC1))
  (NativeUpperPathAPI.sound inv fund seg_okC28))))
  (fk (r:=5118) (h:=13) 13310
  (fk (r:=5118) (h:=14) 21502
  (fk (r:=5118) (h:=15) 37886
  (NativeUpperPathAPI.sound inv fund seg_okC22)
  (fk (r:=37886) (h:=16) 103422
  (NativeUpperPathAPI.sound inv fund seg_okC0)
  (NativeUpperPathAPI.sound inv fund seg_okC14)))
  (NativeUpperPathAPI.sound inv fund seg_okC20))
  (NativeUpperPathAPI.sound inv fund seg_okC24)))
  (NativeUpperPathAPI.sound inv fund seg_okC6))
  (fk (r:=2046) (h:=11) 4094
  (NativeUpperPathAPI.sound inv fund seg_okC55)
  (fk (r:=4094) (h:=12) 8190
  (NativeUpperPathAPI.sound inv fund seg_okC52)
  (fk (r:=8190) (h:=13) 16382
  (NativeUpperPathAPI.sound inv fund seg_okC2)
  (fk (r:=16382) (h:=14) 32766
  (fk (r:=16382) (h:=15) 49150
  (NativeUpperPathAPI.sound inv fund seg_okC27)
  (fk (r:=49150) (h:=16) 114686
  (fk (r:=49150) (h:=17) 180222
  (NativeUpperPathAPI.sound inv fund seg_okC13)
  (fk (r:=180222) (h:=18) 442366
  (fk (r:=180222) (h:=19) 704510
  (NativeUpperPathAPI.sound inv fund seg_okC36)
  (fk (r:=704510) (h:=20) 1753086
  (NativeUpperPathAPI.sound inv fund seg_okC49)
  (fk (r:=1753086) (h:=21) 3850238
  (NativeUpperPathAPI.sound inv fund seg_okC54)
  (NativeUpperPathAPI.sound inv fund seg_okC29))))
  (NativeUpperPathAPI.sound inv fund seg_okC19)))
  (NativeUpperPathAPI.sound inv fund seg_okC50)))
  (NativeUpperPathAPI.sound inv fund seg_okC53)))))))))))))))
  (fk (r:=1) (h:=1) 3
  (fk (r:=1) (h:=2) 5
  (NativeUpperPathAPI.sound inv fund seg_okC7)
  (fk (r:=5) (h:=3) 13
  (NativeUpperPathAPI.sound inv fund seg_okC3)
  (fk (r:=13) (h:=4) 29
  (NativeUpperPathAPI.sound inv fund seg_okC15)
  (fk (r:=29) (h:=5) 61
  (NativeUpperPathAPI.sound inv fund seg_okC8)
  (fk (r:=61) (h:=6) 125
  (NativeUpperPathAPI.sound inv fund seg_okC21)
  (fk (r:=125) (h:=7) 253
  (NativeUpperPathAPI.sound inv fund seg_okC30)
  (fk (r:=253) (h:=8) 509
  (NativeUpperPathAPI.sound inv fund seg_okC39)
  (NativeUpperPathAPI.sound inv fund seg_okC45))))))))
  (NativeUpperPathAPI.sound inv fund seg_okC40)))

/-- The r=12 H16 certificate: every B(12+16z) is Supported. -/
theorem supported_r12 (z : ℕ) :
    NativeProfileFlow.Supported (3262650918149458+4874877920083968*(12+16*z)) := by
  have hs := NativeProfileFlow.assemble (fs := forms) (b := buyer) (by decide)
    (fun hf => ready_all _ hf) graph_r12 z
  have e : value buyer z = 3262650918149458+4874877920083968*(12+16*z) := by
    show 61761185959157074+77998046721343488*z = _
    omega
  rwa [e] at hs

#print axioms supported_r12
end CollatzConjecture.UpperH16R12Assembly
