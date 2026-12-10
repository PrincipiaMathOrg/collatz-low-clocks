import Mathlib
import Collatz.Community.Ledger.TriplingClockTwoCylinderChargedE01
import Collatz.Community.Ledger.TriplingClockTwoCylinderChargedE02
import Collatz.Community.Ledger.TriplingClockTwoCylinderChargedE03
import Collatz.Community.Ledger.TriplingClockTwoCylinderChargedE04
import Collatz.Community.Ledger.TriplingClockTwoCylinderChargedE05
import Collatz.Community.Ledger.TriplingClockTwoCylinderChargedE06
import Collatz.Community.Ledger.TriplingClockTwoCylinderChargedE07
import Collatz.Community.Ledger.TriplingClockTwoCylinderChargedE08
import Collatz.Community.Ledger.TriplingClockTwoCylinderChargedE09
import Collatz.Community.Ledger.TriplingClockTwoCylinderChargedE10
import Collatz.Community.Ledger.TriplingClockTwoCylinderChargedE11

/-! # The clock-three reduction with the `(2;1,4)` cylinder `2^36 ∣ t` charged

`banned` (`TriplingClockTwoCylinderChargedWords`) adds to the 26 landed classes of `TriplingClockThreeTree` the class
`-6 mod 2^40` (every `(2;1,4)` parent `16 t - 6` with `2^36 ∣ t`).  On that cylinder `v = 162 t - 61` lies on the `-17` cycle class where no admitted gate
below `16 t` makes contact (n-649af4ff26, n-ef78aa08ee); charging it closes those parents through
`TriplingLowClockRank.charged` instead (n-db10daf2c2).
`certificate` is the landed clock-three cover with every leaf that bought a gate in the added class
replaced (new words `dictC`, extra binary/ternary splits); its gates avoid all 27 classes.
At the one rank `TriplingChargedClassRank.rank banned` (`n` off the classes, `152 n` on them):

* `interval`: the 38-interval below the rank of any parent with the induction hypothesis;
* `agreement`, `collatz`: the tripling comparison at the free admitted parents, each with the
  induction hypothesis below its own rank, gives every comparison and `ReachesOne n` for all
  positive `n`.  The free admitted parents are the 24 profiles of clocks 2 and 3 of
  `TriplingClockThreeTree`, minus the `(2;1,4)` parents `16 t - 6` with `2^36 ∣ t` (`cylinder_charged`).

Every parent in the added class is closed by `TriplingLowClockRank.charged` from the
interval.  As for every charged class, such a parent `c` is available to the callback at a free
`b` only when `152 c < rank b`. -/

namespace CollatzConjecture.TriplingClockTwoCylinderCharged
open TriplingChargedClassRank
open TriplingLowClockTree (NCover)

set_option maxRecDepth 100000

def r13 : NCover := .three q14 TriplingClockThreeTree.p15 q16
theorem w13 : gSafe banned 38 38 r13 315 864=true := three w14 w15 w16
def r11 : NCover := .three TriplingClockThreeTree.p12 r13 TriplingClockThreeTree.p17
theorem w11 : gSafe banned 38 38 r11 27 288=true := three w12 w13 w17
def r10 : NCover := .two r11 TriplingClockThreeTree.p18
theorem w10 : gSafe banned 38 38 r10 27 144=true := two w11 w18
def r19 : NCover := .three q20 q21 q22
theorem w19 : gSafe banned 38 38 r19 75 144=true := three w20 w21 w22
def r27 : NCover := .three TriplingClockThreeTree.p28 q29 TriplingClockThreeTree.p30
theorem w27 : gSafe banned 38 38 r27 699 864=true := three w28 w29 w30
def r25 : NCover := .two TriplingClockThreeTree.p26 r27
theorem w25 : gSafe banned 38 38 r25 267 432=true := two w26 w27
def r23 : NCover := .three q24 r25 TriplingClockThreeTree.p31
theorem w23 : gSafe banned 38 38 r23 123 144=true := three w24 w25 w31
def r9 : NCover := .three r10 r19 r23
theorem w9 : gSafe banned 38 38 r9 27 48=true := three w10 w19 w23
def r33 : NCover := .three TriplingClockThreeTree.p34 q35 q36
theorem w33 : gSafe banned 38 38 r33 43 144=true := three w34 w35 w36
def r32 : NCover := .three r33 TriplingClockThreeTree.p37 TriplingClockThreeTree.p38
theorem w32 : gSafe banned 38 38 r32 43 48=true := three w33 w37 w38
def r7 : NCover := .three TriplingClockThreeTree.p8 r9 r32
theorem w7 : gSafe banned 38 38 r7 11 16=true := three w8 w9 w32
def r5 : NCover := .two TriplingClockThreeTree.p6 r7
theorem w5 : gSafe banned 38 38 r5 3 8=true := two w6 w7
def r42 : NCover := .three q43 TriplingClockThreeTree.p44 q45
theorem w42 : gSafe banned 38 38 r42 7 144=true := three w43 w44 w45
def r41 : NCover := .three r42 TriplingClockThreeTree.p46 TriplingClockThreeTree.p47
theorem w41 : gSafe banned 38 38 r41 7 48=true := three w42 w46 w47
def r40 : NCover := .three r41 TriplingClockThreeTree.p48 q49
theorem w40 : gSafe banned 38 38 r40 7 16=true := three w41 w48 w49
def r54 : NCover := .three TriplingClockThreeTree.p55 q56 q57
theorem w54 : gSafe banned 38 38 r54 15 864=true := three w55 w56 w57
def r53 : NCover := .three r54 q58 q59
theorem w53 : gSafe banned 38 38 r53 15 288=true := three w54 w58 w59
def r61 : NCover := .two q62 q63
theorem w61 : gSafe banned 38 38 r61 159 864=true := two w62 w63
def r64 : NCover := .three TriplingClockThreeTree.p65 q66 TriplingClockThreeTree.p67
theorem w64 : gSafe banned 38 38 r64 447 864=true := three w65 w66 w67
def r68 : NCover := .three q69 TriplingClockThreeTree.p70 TriplingClockThreeTree.p71
theorem w68 : gSafe banned 38 38 r68 735 864=true := three w69 w70 w71
def r60 : NCover := .three r61 r64 r68
theorem w60 : gSafe banned 38 38 r60 159 288=true := three w61 w64 w68
def r52 : NCover := .two r53 r60
theorem w52 : gSafe banned 38 38 r52 15 144=true := two w53 w60
def r73 : NCover := .three q74 q75 q76
theorem w73 : gSafe banned 38 38 r73 63 432=true := three w74 w75 w76
def r79 : NCover := .two q80 q81
theorem w79 : gSafe banned 38 38 r79 639 864=true := two w80 w81
def r77 : NCover := .two q78 r79
theorem w77 : gSafe banned 38 38 r77 207 432=true := two w78 w79
def r85 : NCover := .two TriplingClockThreeTree.p86 q87
theorem w85 : gSafe banned 38 38 r85 1215 2592=true := two w86 w87
def r83 : NCover := .three q84 r85 q88
theorem w83 : gSafe banned 38 38 r83 351 864=true := three w84 w85 w88
def r82 : NCover := .two r83 q89
theorem w82 : gSafe banned 38 38 r82 351 432=true := two w83 w89
def r72 : NCover := .three r73 r77 r82
theorem w72 : gSafe banned 38 38 r72 63 144=true := three w73 w77 w82
def r92 : NCover := .three q93 TriplingClockThreeTree.p94 q95
theorem w92 : gSafe banned 38 38 r92 255 288=true := three w93 w94 w95
def r90 : NCover := .two q91 r92
theorem w90 : gSafe banned 38 38 r90 111 144=true := two w91 w92
def r51 : NCover := .three r52 r72 r90
theorem w51 : gSafe banned 38 38 r51 15 48=true := three w52 w72 w90
def r102 : NCover := .two q103 TriplingClockThreeTree.p104
theorem w102 : gSafe banned 38 38 r102 1375 2592=true := two w103 w104
def r100 : NCover := .two q101 r102
theorem w100 : gSafe banned 38 38 r100 79 1296=true := two w101 w102
def r99 : NCover := .three r100 TriplingClockThreeTree.p105 q106
theorem w99 : gSafe banned 38 38 r99 79 432=true := three w100 w105 w106
def r111 : NCover := .two q112 q113
theorem w111 : gSafe banned 38 38 r111 1087 2592=true := two w112 w113
def r110 : NCover := .two r111 TriplingClockThreeTree.p114
theorem w110 : gSafe banned 38 38 r110 1087 1296=true := two w111 w114
def r107 : NCover := .three q108 q109 r110
theorem w107 : gSafe banned 38 38 r107 223 432=true := three w108 w109 w110
def r118 : NCover := .two q119 q120
theorem w118 : gSafe banned 38 38 r118 799 2592=true := two w119 w120
def r117 : NCover := .two r118 q121
theorem w117 : gSafe banned 38 38 r117 799 1296=true := two w118 w121
def r133 : NCover := .two TriplingClockThreeTree.p134 q135
theorem w133 : gSafe banned 38 38 r133 41407 82944=true := two w134 w135
def r132 : NCover := .two r133 TriplingClockThreeTree.p136
theorem w132 : gSafe banned 38 38 r132 41407 41472=true := two w133 w136
def r130 : NCover := .two TriplingClockThreeTree.p131 r132
theorem w130 : gSafe banned 38 38 r130 20671 20736=true := two w131 w132
def r128 : NCover := .two TriplingClockThreeTree.p129 r130
theorem w128 : gSafe banned 38 38 r128 10303 10368=true := two w129 w130
def r126 : NCover := .two TriplingClockThreeTree.p127 r128
theorem w126 : gSafe banned 38 38 r126 5119 5184=true := two w127 w128
def r124 : NCover := .two q125 r126
theorem w124 : gSafe banned 38 38 r124 2527 2592=true := two w125 w126
def r122 : NCover := .two q123 r124
theorem w122 : gSafe banned 38 38 r122 1231 1296=true := two w123 w124
def r115 : NCover := .three q116 r117 r122
theorem w115 : gSafe banned 38 38 r115 367 432=true := three w116 w117 w122
def r98 : NCover := .three r99 r107 r115
theorem w98 : gSafe banned 38 38 r98 79 144=true := three w99 w107 w115
def r146 : NCover := .three q147 TriplingClockThreeTree.p148 q149
theorem w146 : gSafe banned 38 38 r146 31231 41472=true := three w147 w148 w149
def r144 : NCover := .two TriplingClockThreeTree.p145 r146
theorem w144 : gSafe banned 38 38 r144 10495 20736=true := two w145 w146
def r142 : NCover := .two TriplingClockThreeTree.p143 r144
theorem w142 : gSafe banned 38 38 r142 127 10368=true := two w143 w144
def r141 : NCover := .two r142 TriplingClockThreeTree.p150
theorem w141 : gSafe banned 38 38 r141 127 5184=true := two w142 w150
def r140 : NCover := .two r141 TriplingClockThreeTree.p151
theorem w140 : gSafe banned 38 38 r140 127 2592=true := two w141 w151
def r139 : NCover := .three r140 TriplingClockThreeTree.p152 TriplingClockThreeTree.p153
theorem w139 : gSafe banned 38 38 r139 127 864=true := three w140 w152 w153
def r138 : NCover := .two r139 q154
theorem w138 : gSafe banned 38 38 r138 127 432=true := two w139 w154
def r137 : NCover := .three r138 q155 q156
theorem w137 : gSafe banned 38 38 r137 127 144=true := three w138 w155 w156
def r96 : NCover := .three TriplingClockThreeTree.p97 r98 r137
theorem w96 : gSafe banned 38 38 r96 31 48=true := three w97 w98 w137
def r50 : NCover := .three r51 r96 TriplingClockThreeTree.p157
theorem w50 : gSafe banned 38 38 r50 15 16=true := three w51 w96 w157
def r39 : NCover := .two r40 r50
theorem w39 : gSafe banned 38 38 r39 7 8=true := two w40 w50
def r4 : NCover := .two r5 r39
theorem w4 : gSafe banned 38 38 r4 3 4=true := two w5 w39
def r3 : NCover := .two r4 TriplingClockThreeTree.p158
theorem w3 : gSafe banned 38 38 r3 3 2=true := two w4 w158
def r1 : NCover := .two TriplingClockThreeTree.p2 r3
theorem w1 : gSafe banned 38 38 r1 2 1=true := two w2 w3

/-- The repaired clock-three cover of every integer from 2 on, with gates only at forms that avoid
every class of `banned`. -/
theorem certificate : gSafe banned 38 38 r1 2 1=true := w1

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

/-- Every `(2;1,4)` parent on the cylinder `2^36 ∣ t` is charged. -/
theorem cylinder_charged {t : ℕ} (h : 2^36 ∣ t) (ht : 0 < t) : ¬ Free banned (16*t-6) := by
  intro hf
  have hm := hf (1099511627776, 1099511627770) (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨k, rfl⟩ := h
  dsimp only at hm
  apply hm
  norm_num at ht ⊢
  omega

#print axioms certificate
#print axioms cylinder_charged
#print axioms interval
#print axioms agreement
#print axioms collatz

end CollatzConjecture.TriplingClockTwoCylinderCharged
