import Mathlib
import Collatz.Community.Ledger.TriplingClockThreeSixEightA
import Collatz.Community.Ledger.TriplingClockThreeSixEightB
import Collatz.Community.Ledger.TriplingClockThreeSixEightC

/-! # The clock-three reduction with the whole profile (3;6,8) charged

`banned` adds the single class `4672 mod 9216` to the 26 classes of `TriplingClockThreeTree.banned`.
By `TriplingClockThreeSixEightClass.marked_iff` that class is exactly the admitted parents of the
physical profile `(g,d,D) = (3,6,8)`.  The landed clock-three cover buys no gate in it, so the
same tree is accepted against the longer list (`certificate`).  At the one rank
`TriplingChargedClassRank.rank banned` (`n` off the 27 classes, `152 n` on them):

* `interval`: the 38-interval below the rank of any parent with the induction hypothesis;
* `agreement`, `collatz`: the tripling comparison at the free admitted parents, each with the
  induction hypothesis below its own rank, gives every comparison and `ReachesOne n` for all
  positive `n`.  The free admitted parents are the 23 profiles of clocks 2 and 3 other than
  `(3;6,8)`: `(2;d,d+2)`, `(2;d,d+3)` for `1 ≤ d ≤ 6`; `(3;0,3)`; `(3;d,d+2)`, `(3;d,d+3)` for
  `1 ≤ d ≤ 5`.

Every parent of `(3;6,8)` is closed by `TriplingLowClockRank.charged` from the interval.  As for
every charged class, a parent `c` of `(3;6,8)` is available to the callback at a free `b` only
when `152 c < rank b`. -/

namespace CollatzConjecture.TriplingClockThreeSixEight
open TriplingChargedClassRank

set_option maxRecDepth 100000

/-- The 26 classes of the landed clock-three rank and the class of the profile `(3;6,8)`. -/
abbrev banned : List (ℕ × ℕ) := (9216,4672) :: TriplingClockThreeTree.banned

theorem w13 : gSafe banned 38 38 TriplingClockThreeTree.p13 315 864=true := three w14 w15 w16
theorem w11 : gSafe banned 38 38 TriplingClockThreeTree.p11 27 288=true := three w12 w13 w17
theorem w10 : gSafe banned 38 38 TriplingClockThreeTree.p10 27 144=true := two w11 w18
theorem w19 : gSafe banned 38 38 TriplingClockThreeTree.p19 75 144=true := three w20 w21 w22
theorem w27 : gSafe banned 38 38 TriplingClockThreeTree.p27 699 864=true := three w28 w29 w30
theorem w25 : gSafe banned 38 38 TriplingClockThreeTree.p25 267 432=true := two w26 w27
theorem w23 : gSafe banned 38 38 TriplingClockThreeTree.p23 123 144=true := three w24 w25 w31
theorem w9 : gSafe banned 38 38 TriplingClockThreeTree.p9 27 48=true := three w10 w19 w23
theorem w33 : gSafe banned 38 38 TriplingClockThreeTree.p33 43 144=true := three w34 w35 w36
theorem w32 : gSafe banned 38 38 TriplingClockThreeTree.p32 43 48=true := three w33 w37 w38
theorem w7 : gSafe banned 38 38 TriplingClockThreeTree.p7 11 16=true := three w8 w9 w32
theorem w5 : gSafe banned 38 38 TriplingClockThreeTree.p5 3 8=true := two w6 w7
theorem w42 : gSafe banned 38 38 TriplingClockThreeTree.p42 7 144=true := three w43 w44 w45
theorem w41 : gSafe banned 38 38 TriplingClockThreeTree.p41 7 48=true := three w42 w46 w47
theorem w40 : gSafe banned 38 38 TriplingClockThreeTree.p40 7 16=true := three w41 w48 w49
theorem w54 : gSafe banned 38 38 TriplingClockThreeTree.p54 15 864=true := three w55 w56 w57
theorem w53 : gSafe banned 38 38 TriplingClockThreeTree.p53 15 288=true := three w54 w58 w59
theorem w61 : gSafe banned 38 38 TriplingClockThreeTree.p61 159 864=true := two w62 w63
theorem w64 : gSafe banned 38 38 TriplingClockThreeTree.p64 447 864=true := three w65 w66 w67
theorem w68 : gSafe banned 38 38 TriplingClockThreeTree.p68 735 864=true := three w69 w70 w71
theorem w60 : gSafe banned 38 38 TriplingClockThreeTree.p60 159 288=true := three w61 w64 w68
theorem w52 : gSafe banned 38 38 TriplingClockThreeTree.p52 15 144=true := two w53 w60
theorem w73 : gSafe banned 38 38 TriplingClockThreeTree.p73 63 432=true := three w74 w75 w76
theorem w79 : gSafe banned 38 38 TriplingClockThreeTree.p79 639 864=true := two w80 w81
theorem w77 : gSafe banned 38 38 TriplingClockThreeTree.p77 207 432=true := two w78 w79
theorem w85 : gSafe banned 38 38 TriplingClockThreeTree.p85 1215 2592=true := two w86 w87
theorem w83 : gSafe banned 38 38 TriplingClockThreeTree.p83 351 864=true := three w84 w85 w88
theorem w82 : gSafe banned 38 38 TriplingClockThreeTree.p82 351 432=true := two w83 w89
theorem w72 : gSafe banned 38 38 TriplingClockThreeTree.p72 63 144=true := three w73 w77 w82
theorem w92 : gSafe banned 38 38 TriplingClockThreeTree.p92 255 288=true := three w93 w94 w95
theorem w90 : gSafe banned 38 38 TriplingClockThreeTree.p90 111 144=true := two w91 w92
theorem w51 : gSafe banned 38 38 TriplingClockThreeTree.p51 15 48=true := three w52 w72 w90
theorem w102 : gSafe banned 38 38 TriplingClockThreeTree.p102 1375 2592=true := two w103 w104
theorem w100 : gSafe banned 38 38 TriplingClockThreeTree.p100 79 1296=true := two w101 w102
theorem w99 : gSafe banned 38 38 TriplingClockThreeTree.p99 79 432=true := three w100 w105 w106
theorem w111 : gSafe banned 38 38 TriplingClockThreeTree.p111 1087 2592=true := two w112 w113
theorem w110 : gSafe banned 38 38 TriplingClockThreeTree.p110 1087 1296=true := two w111 w114
theorem w107 : gSafe banned 38 38 TriplingClockThreeTree.p107 223 432=true := three w108 w109 w110
theorem w118 : gSafe banned 38 38 TriplingClockThreeTree.p118 799 2592=true := two w119 w120
theorem w117 : gSafe banned 38 38 TriplingClockThreeTree.p117 799 1296=true := two w118 w121
theorem w133 : gSafe banned 38 38 TriplingClockThreeTree.p133 41407 82944=true := two w134 w135
theorem w132 : gSafe banned 38 38 TriplingClockThreeTree.p132 41407 41472=true := two w133 w136
theorem w130 : gSafe banned 38 38 TriplingClockThreeTree.p130 20671 20736=true := two w131 w132
theorem w128 : gSafe banned 38 38 TriplingClockThreeTree.p128 10303 10368=true := two w129 w130
theorem w126 : gSafe banned 38 38 TriplingClockThreeTree.p126 5119 5184=true := two w127 w128
theorem w124 : gSafe banned 38 38 TriplingClockThreeTree.p124 2527 2592=true := two w125 w126
theorem w122 : gSafe banned 38 38 TriplingClockThreeTree.p122 1231 1296=true := two w123 w124
theorem w115 : gSafe banned 38 38 TriplingClockThreeTree.p115 367 432=true := three w116 w117 w122
theorem w98 : gSafe banned 38 38 TriplingClockThreeTree.p98 79 144=true := three w99 w107 w115
theorem w146 : gSafe banned 38 38 TriplingClockThreeTree.p146 31231 41472=true := three w147 w148 w149
theorem w144 : gSafe banned 38 38 TriplingClockThreeTree.p144 10495 20736=true := two w145 w146
theorem w142 : gSafe banned 38 38 TriplingClockThreeTree.p142 127 10368=true := two w143 w144
theorem w141 : gSafe banned 38 38 TriplingClockThreeTree.p141 127 5184=true := two w142 w150
theorem w140 : gSafe banned 38 38 TriplingClockThreeTree.p140 127 2592=true := two w141 w151
theorem w139 : gSafe banned 38 38 TriplingClockThreeTree.p139 127 864=true := three w140 w152 w153
theorem w138 : gSafe banned 38 38 TriplingClockThreeTree.p138 127 432=true := two w139 w154
theorem w137 : gSafe banned 38 38 TriplingClockThreeTree.p137 127 144=true := three w138 w155 w156
theorem w96 : gSafe banned 38 38 TriplingClockThreeTree.p96 31 48=true := three w97 w98 w137
theorem w50 : gSafe banned 38 38 TriplingClockThreeTree.p50 15 16=true := three w51 w96 w157
theorem w39 : gSafe banned 38 38 TriplingClockThreeTree.p39 7 8=true := two w40 w50
theorem w4 : gSafe banned 38 38 TriplingClockThreeTree.p4 3 4=true := two w5 w39
theorem w3 : gSafe banned 38 38 TriplingClockThreeTree.p3 3 2=true := two w4 w158
theorem w1 : gSafe banned 38 38 TriplingClockThreeTree.p1 2 1=true := two w2 w3

/-- The landed clock-three cover of every integer from 2 on, with gates only at forms that avoid
the 27 classes of `banned`. -/
theorem certificate : gSafe banned 38 38 TriplingClockThreeTree.p1 2 1=true := w1

/-- The 38-interval at any rank with the free prices. -/
theorem interval {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices banned V)
    {B n : ℕ} (below : TriplingAgreementBelowWith V P B)
    (pos : 0<n) (fee : 38*n<V B) : P n ↔ P 1 :=
  interval_of certificate hp price below pos fee

/-- The comparisons at the free parents, each under induction below its own rank, give the
comparison at every admitted parent. -/
theorem agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ b, 0<b → b%9=1 → Free banned b →
      TriplingAgreementBelowWith (rank banned) P b → (P b ↔ P (9*b-1)))
    {b : ℕ} (pos : 0<b) (adm : b%9=1) : P b ↔ P (9*b-1) :=
  agreement_of certificate hp callback pos adm

/-- The whole conjecture from the free parents at the one rank `rank banned`. -/
theorem collatz
    (callback : ∀ b, 0<b → b%9=1 → Free banned b →
      TriplingAgreementBelowWith (rank banned) ReachesOne b →
        (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0<n) : ReachesOne n :=
  collatz_of certificate callback n pos

#print axioms certificate
#print axioms interval
#print axioms agreement
#print axioms collatz

end CollatzConjecture.TriplingClockThreeSixEight
