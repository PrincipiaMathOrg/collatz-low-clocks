import Mathlib
import Collatz.Community.Ledger.TriplingEightProfilesTreeA1
import Collatz.Community.Ledger.TriplingEightProfilesTreeA2
import Collatz.Community.Ledger.TriplingEightProfilesTreeA3
import Collatz.Community.Ledger.TriplingEightProfilesTreeA4
import Collatz.Community.Ledger.TriplingEightProfilesTreeA5
import Collatz.Community.Ledger.TriplingEightProfilesTreeB
import Collatz.Community.Ledger.TriplingEightProfilesTreeC1
import Collatz.Community.Ledger.TriplingEightProfilesTreeC2
import Collatz.Community.Ledger.TriplingEightProfilesTreeC3
import Collatz.Community.Ledger.TriplingEightProfilesTreeC4
import Collatz.Community.Ledger.TriplingEightProfilesTreeD

/-! # The TriplingEightProfiles tree: the cover and the reduction to 8 rows

`certificate` is an accepted cover of every integer from 2 on whose gates avoid all classes of
`banned`.  The list is a list of residues of admitted parents: an admitted parent (`b % 9 = 1`) is
off the list exactly when it lies in one of the 8 rows `(g;d,D)`
  (2;1,3), (2;1,4), (2;2,4), (2;2,5), (2;3,5), (3;0,3), (3;1,3), (3;2,5).
Compared with `TriplingThirteenProfilesTree.banned`, all admitted parents of the rows
  (2;3,6), (2;4,6), (2;4,7), (3;2,4), (3;3,5)
are charged, and the classes of that list which are not rows (`2^40`, `3^14`, ...) are not used.  At
the one rank `TriplingChargedClassRank.rank banned` (`n` off the classes, `152 n` on them):

* `interval`: the 38-interval below the rank of any parent with the induction hypothesis;
* `agreement`, `collatz`: the tripling comparison at the free admitted parents, each with the
  induction hypothesis below its own rank, gives every comparison and `ReachesOne n` for all
  positive `n`.

The induction hypothesis is the one at this rank: a charged parent `c` is available to the
callback at `b` only when `152 c < rank b`. -/

namespace CollatzConjecture.TriplingEightProfilesTree
open TriplingChargedClassRank
open TriplingLowClockTree (NCover)

def q13 : NCover := .three q14 q15 q16
theorem w13 : gSafe banned 38 38 q13 315 864=true := three w14 w15 w16
def q11 : NCover := .three q12 q13 q17
theorem w11 : gSafe banned 38 38 q11 27 288=true := three w12 w13 w17
def q10 : NCover := .two q11 q18
theorem w10 : gSafe banned 38 38 q10 27 144=true := two w11 w18
def q19 : NCover := .three q20 q21 q22
theorem w19 : gSafe banned 38 38 q19 75 144=true := three w20 w21 w22
def q27 : NCover := .three q28 q29 q30
theorem w27 : gSafe banned 38 38 q27 699 864=true := three w28 w29 w30
def q25 : NCover := .two q26 q27
theorem w25 : gSafe banned 38 38 q25 267 432=true := two w26 w27
def q23 : NCover := .three q24 q25 q31
theorem w23 : gSafe banned 38 38 q23 123 144=true := three w24 w25 w31
def q9 : NCover := .three q10 q19 q23
theorem w9 : gSafe banned 38 38 q9 27 48=true := three w10 w19 w23
def q33 : NCover := .three q34 q35 q36
theorem w33 : gSafe banned 38 38 q33 43 144=true := three w34 w35 w36
def q32 : NCover := .three q33 q37 q38
theorem w32 : gSafe banned 38 38 q32 43 48=true := three w33 w37 w38
def q7 : NCover := .three q8 q9 q32
theorem w7 : gSafe banned 38 38 q7 11 16=true := three w8 w9 w32
def q5 : NCover := .two q6 q7
theorem w5 : gSafe banned 38 38 q5 3 8=true := two w6 w7
def q42 : NCover := .three q43 q44 q45
theorem w42 : gSafe banned 38 38 q42 7 144=true := three w43 w44 w45
def q41 : NCover := .three q42 q46 q47
theorem w41 : gSafe banned 38 38 q41 7 48=true := three w42 w46 w47
def q40 : NCover := .three q41 q48 q49
theorem w40 : gSafe banned 38 38 q40 7 16=true := three w41 w48 w49
def q54 : NCover := .three q55 q56 q57
theorem w54 : gSafe banned 38 38 q54 15 864=true := three w55 w56 w57
def q53 : NCover := .three q54 q58 q59
theorem w53 : gSafe banned 38 38 q53 15 288=true := three w54 w58 w59
def q61 : NCover := .two q62 q63
theorem w61 : gSafe banned 38 38 q61 159 864=true := two w62 w63
def q64 : NCover := .three q65 q66 q67
theorem w64 : gSafe banned 38 38 q64 447 864=true := three w65 w66 w67
def q68 : NCover := .three q69 q70 q71
theorem w68 : gSafe banned 38 38 q68 735 864=true := three w69 w70 w71
def q60 : NCover := .three q61 q64 q68
theorem w60 : gSafe banned 38 38 q60 159 288=true := three w61 w64 w68
def q52 : NCover := .two q53 q60
theorem w52 : gSafe banned 38 38 q52 15 144=true := two w53 w60
def q73 : NCover := .three q74 q75 q76
theorem w73 : gSafe banned 38 38 q73 63 432=true := three w74 w75 w76
def q79 : NCover := .two q80 q81
theorem w79 : gSafe banned 38 38 q79 639 864=true := two w80 w81
def q77 : NCover := .two q78 q79
theorem w77 : gSafe banned 38 38 q77 207 432=true := two w78 w79
def q85 : NCover := .two q86 q87
theorem w85 : gSafe banned 38 38 q85 1215 2592=true := two w86 w87
def q83 : NCover := .three q84 q85 q88
theorem w83 : gSafe banned 38 38 q83 351 864=true := three w84 w85 w88
def q82 : NCover := .two q83 q89
theorem w82 : gSafe banned 38 38 q82 351 432=true := two w83 w89
def q72 : NCover := .three q73 q77 q82
theorem w72 : gSafe banned 38 38 q72 63 144=true := three w73 w77 w82
def q92 : NCover := .three q93 q94 q95
theorem w92 : gSafe banned 38 38 q92 255 288=true := three w93 w94 w95
def q90 : NCover := .two q91 q92
theorem w90 : gSafe banned 38 38 q90 111 144=true := two w91 w92
def q51 : NCover := .three q52 q72 q90
theorem w51 : gSafe banned 38 38 q51 15 48=true := three w52 w72 w90
def q102 : NCover := .two q103 q104
theorem w102 : gSafe banned 38 38 q102 1375 2592=true := two w103 w104
def q100 : NCover := .two q101 q102
theorem w100 : gSafe banned 38 38 q100 79 1296=true := two w101 w102
def q99 : NCover := .three q100 q105 q106
theorem w99 : gSafe banned 38 38 q99 79 432=true := three w100 w105 w106
def q111 : NCover := .two q112 q113
theorem w111 : gSafe banned 38 38 q111 1087 2592=true := two w112 w113
def q110 : NCover := .two q111 q114
theorem w110 : gSafe banned 38 38 q110 1087 1296=true := two w111 w114
def q107 : NCover := .three q108 q109 q110
theorem w107 : gSafe banned 38 38 q107 223 432=true := three w108 w109 w110
def q118 : NCover := .two q119 q120
theorem w118 : gSafe banned 38 38 q118 799 2592=true := two w119 w120
def q117 : NCover := .two q118 q121
theorem w117 : gSafe banned 38 38 q117 799 1296=true := two w118 w121
def q133 : NCover := .two q134 q135
theorem w133 : gSafe banned 38 38 q133 41407 82944=true := two w134 w135
def q132 : NCover := .two q133 q136
theorem w132 : gSafe banned 38 38 q132 41407 41472=true := two w133 w136
def q130 : NCover := .two q131 q132
theorem w130 : gSafe banned 38 38 q130 20671 20736=true := two w131 w132
def q128 : NCover := .two q129 q130
theorem w128 : gSafe banned 38 38 q128 10303 10368=true := two w129 w130
def q126 : NCover := .two q127 q128
theorem w126 : gSafe banned 38 38 q126 5119 5184=true := two w127 w128
def q124 : NCover := .two q125 q126
theorem w124 : gSafe banned 38 38 q124 2527 2592=true := two w125 w126
def q122 : NCover := .two q123 q124
theorem w122 : gSafe banned 38 38 q122 1231 1296=true := two w123 w124
def q115 : NCover := .three q116 q117 q122
theorem w115 : gSafe banned 38 38 q115 367 432=true := three w116 w117 w122
def q98 : NCover := .three q99 q107 q115
theorem w98 : gSafe banned 38 38 q98 79 144=true := three w99 w107 w115
def q146 : NCover := .three q147 q148 q149
theorem w146 : gSafe banned 38 38 q146 31231 41472=true := three w147 w148 w149
def q144 : NCover := .two q145 q146
theorem w144 : gSafe banned 38 38 q144 10495 20736=true := two w145 w146
def q142 : NCover := .two q143 q144
theorem w142 : gSafe banned 38 38 q142 127 10368=true := two w143 w144
def q141 : NCover := .two q142 q150
theorem w141 : gSafe banned 38 38 q141 127 5184=true := two w142 w150
def q140 : NCover := .two q141 q151
theorem w140 : gSafe banned 38 38 q140 127 2592=true := two w141 w151
def q139 : NCover := .three q140 q152 q153
theorem w139 : gSafe banned 38 38 q139 127 864=true := three w140 w152 w153
def q138 : NCover := .two q139 q154
theorem w138 : gSafe banned 38 38 q138 127 432=true := two w139 w154
def q137 : NCover := .three q138 q155 q156
theorem w137 : gSafe banned 38 38 q137 127 144=true := three w138 w155 w156
def q96 : NCover := .three q97 q98 q137
theorem w96 : gSafe banned 38 38 q96 31 48=true := three w97 w98 w137
def q50 : NCover := .three q51 q96 q157
theorem w50 : gSafe banned 38 38 q50 15 16=true := three w51 w96 w157
def q39 : NCover := .two q40 q50
theorem w39 : gSafe banned 38 38 q39 7 8=true := two w40 w50
def q4 : NCover := .two q5 q39
theorem w4 : gSafe banned 38 38 q4 3 4=true := two w5 w39
def q3 : NCover := .two q4 q158
theorem w3 : gSafe banned 38 38 q3 3 2=true := two w4 w158
def q1 : NCover := .two q2 q3
theorem w1 : gSafe banned 38 38 q1 2 1=true := two w2 w3

/-- The cover of every integer from 2 on, with gates only at forms that avoid `banned`. -/
theorem certificate : gSafe banned 38 38 q1 2 1=true := w1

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

/-- The cover, stated at the list `TriplingClockTwoNine.marks ++ [(288,82)]`. -/
theorem certificate_marks :
    gSafe (TriplingClockTwoNine.marks ++ [(288,82)]) 38 38 q1 2 1=true := by
  rw [← banned_eq]
  exact certificate

#print axioms certificate_marks
#print axioms certificate
#print axioms interval
#print axioms agreement
#print axioms collatz

end CollatzConjecture.TriplingEightProfilesTree
