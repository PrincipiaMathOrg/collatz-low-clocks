import Mathlib
import Collatz.Community.Ledger.TriplingEighteenProfilesTreeB

/-! # The TriplingEighteenProfiles tree: last chunks and the reduction to 18 profiles

`certificate` is an accepted cover of every integer from 2 on whose gates avoid all classes of
`banned`: the 26 classes of `TriplingClockThreeTree.banned` (every clock from 4 on, `(3;6,9)`,
`55 mod 72`, the multiples of 128, nine older classes) and the classes of 6 more profiles
`(g;d,D)`.  At the one rank `TriplingChargedClassRank.rank banned` (`n` off the classes, `152 n`
on them):

* `interval`: the 38-interval below the rank of any parent with the induction hypothesis;
* `agreement`, `collatz`: the tripling comparison at the free admitted parents, each with the
  induction hypothesis below its own rank, gives every comparison and `ReachesOne n` for all
  positive `n`.  The free admitted parents are the 18 profiles
  (2;1,3), (2;1,4), (2;2,4), (2;2,5), (2;3,5), (2;3,6), (2;4,6), (2;4,7), (2;5,7), (2;5,8), 
  (2;6,8), (2;6,9), (3;0,3), (3;1,3), (3;1,4), (3;2,4), (3;2,5), (3;3,5).

The induction hypothesis is the one at this rank: a charged parent `c` is available to the
callback at `b` only when `152 c < rank b`. -/

namespace CollatzConjecture.TriplingEighteenProfilesTree
open TriplingChargedClassRank
open TriplingLowClockTree (NCover)

set_option maxRecDepth 100000

def q106 : NCover := patched TriplingClockThreeTree.p106 [31,272] 0x5297e31bb03dd4b7314b03dd4b7020f15f
theorem w106 : gSafe banned 38 38 q106 943 1296=true := by decide +kernel
def q99 : NCover := .three q100 q105 q106
theorem w99 : gSafe banned 38 38 q99 79 432=true := three w100 w105 w106
def q108 : NCover := patched TriplingClockThreeTree.p108 [12,30,31,32,33,34,35,40,41,42,43,44,45,46,47,48,66,67,69,70,71,72,73,75,76,77,78,81,83,85,132,143,147] 0x738381cfaa74ec1cf073c1cf073c1cf073c1cf073c1cf4541e077618f3178d0ef8ba3438d0ea3438d0ec4ae3438d0e3438d0d5802d4bedf01fc62d5ca3d71af2f63c55f04771df6fcbc79f0cf670cfcb802d802d15db657e29b802d515db657e29b802e00b600b55670d6537594dcbd8f157c11d653794de53794dd4c44ef5bc2dcc08c0f7bf6d94de5373f2e00b553f2d59c3594dd65372f63cd9f0476537653794de537594de5374c08c0f7bf6cc44ef5bc2de00b802d802d802c576d95f8a6eb9bcb8f2e3ae6f2e3ac38eb0e3c38ec38ec38ec23f0e3c38f0e3c38f0e3c38f0e3c38eb0e3b0e3c38f34bc38f0e3c38e87ee1fba1fb87ef0bbbeee4640f2c350ac6a0c0f7c22e0af1a8303de2771a8303de27786a0c0f789df27bbdfc6a0c0f789dd6a9dce9dce9dce7739dce7739dce7739dce773a7739dce7731b8c6a0c0f7c22d1a8303df08b6a9dce7739dce7739dce773a9dce7739dce7739dcc6e3cdef1d3cdef1d346a0c0f7c22d1b8ea7739dce7739dcea9dce9dce9dce7739dce7739dce7739dce7739dcd67731b8f33fac8aec49f22bc8af22bb22bc8af373c8aec0dec0df273c0df27346a0c0f7c22d1b8e7735305703df0fbc43dc4ff32f
theorem w108 : gSafe banned 38 38 q108 223 1296=true := by decide +kernel
def q109 : NCover := patched TriplingClockThreeTree.p109 [146] 0x7237
theorem w109 : gSafe banned 38 38 q109 655 1296=true := by decide +kernel
def q112 : NCover := patched TriplingClockThreeTree.p112 [68,70,75,77,78,79,81,82,143,146,148,149,150,187] 0x618cc6338633bffe18cc63318cc63318cc633c50e18ce18cefff18cc633abffc63318cc63318cf3a318cc63318cc63318ce8633bffc63318cc633
theorem w112 : gSafe banned 38 38 q112 1087 5184=true := by decide +kernel
def q113 : NCover := patched TriplingClockThreeTree.p113 [25,28,29,44,46,47,49,50,51,52,54,121,122,123,125,126,128,129,169,174,176,177,187,190,191,192,193,194,196,197,199,200,202,203,204,205,207,208,215,216,223] 0x727fcc8f27fb36ecdbacdbb36ec48ecdbb36ecdbacdbb36eb36ecdbbffeb36eb36efffb36ecdbacdbacdbb36f123b36ecdbb36ecdbac48ecdbb36ecdbb36ecdbb36ecdbab36ecdbbffecdbb36e8c7210d43f210d297e30a303dd4b730a303dd4b78c28c0f752de30eb03dd4b730a303dd4b730a303dd4b730a303dd4b750ff0e7b4eeb4ef323b4eed3bcc8d17fd5fff0dcb03dd7138527f1e3624c527e753624c527e753624d44d344d3202d43ec4d350ff0e7b4ef323b4eeb4eed3bcc8d728f571e7bf2f1df71af5c35f04f2f5fbdaf03bc33f3234506db93604e8134506db93604e813
theorem w113 : gSafe banned 38 38 q113 3679 5184=true := by decide +kernel
def q111 : NCover := .two q112 q113
theorem w111 : gSafe banned 38 38 q111 1087 2592=true := two w112 w113
def q114 : NCover := TriplingClockThreeTree.p114
theorem w114 : gSafe banned 38 38 q114 2383 2592=true := by decide +kernel
def q110 : NCover := .two q111 q114
theorem w110 : gSafe banned 38 38 q110 1087 1296=true := two w111 w114
def q107 : NCover := .three q108 q109 q110
theorem w107 : gSafe banned 38 38 q107 223 432=true := three w108 w109 w110
def q116 : NCover := patched TriplingClockThreeTree.p116 [232,244,270,326] 0x5297da010c04325fcce5c0f752df23329cd297d29ce8cc2c0f752df2f3cbccc0fc0f752df2f3ce7d8ce6c0f7ca2cce6c0f7ca2e15bf25715bd4bf3ef83bf8f2d35cbdd93cd6534d2b1ec303dd4fb
theorem w116 : gSafe banned 38 38 q116 367 1296=true := by decide +kernel
def q119 : NCover := patched TriplingClockThreeTree.p119 [58,71] 0x1301b03defaf5ac59ec59f16730df03dd4b7c59eac59c13f04ff16704ff167c59f16729cca5f
theorem w119 : gSafe banned 38 38 q119 799 5184=true := by decide +kernel
def q120 : NCover := TriplingClockThreeTree.p120
theorem w120 : gSafe banned 38 38 q120 3391 5184=true := by decide +kernel
def q118 : NCover := .two q119 q120
theorem w118 : gSafe banned 38 38 q118 799 2592=true := two w119 w120
def q121 : NCover := patched TriplingClockThreeTree.p121 [6,82,192] 0x46a31a8c6a3
theorem w121 : gSafe banned 38 38 q121 2095 2592=true := by decide +kernel
def q117 : NCover := .two q118 q121
theorem w117 : gSafe banned 38 38 q117 799 1296=true := two w118 w121
def q123 : NCover := patched TriplingClockThreeTree.p123 [32,115] 0x11a8c6a3
theorem w123 : gSafe banned 38 38 q123 1231 2592=true := by decide +kernel
def q125 : NCover := patched TriplingClockThreeTree.p125 [21,29,74,160,167,226] 0x5a077c1df326703dd4b732fb03dd4b7326703dd4b7297f3534a5f8c7dc0f752dcc7dc0f752dd2ffbc3df22f29cd297e801f007e31b303dd4b732cf03dd4b7a32cf03dd4b732cf03dd4b7601ccb3c0f752dccb3c0f752dcc73c0f752dcc6cc0f752dd297e192cca9c0f752dcc29c0f752df353
theorem w125 : gSafe banned 38 38 q125 2527 5184=true := by decide +kernel
def q127 : NCover := TriplingClockThreeTree.p127
theorem w127 : gSafe banned 38 38 q127 5119 10368=true := by decide +kernel
def q129 : NCover := TriplingClockThreeTree.p129
theorem w129 : gSafe banned 38 38 q129 10303 20736=true := by decide +kernel
def q131 : NCover := TriplingClockThreeTree.p131
theorem w131 : gSafe banned 38 38 q131 20671 41472=true := by decide +kernel
def q134 : NCover := TriplingClockThreeTree.p134
theorem w134 : gSafe banned 38 38 q134 41407 165888=true := by decide +kernel
def q135 : NCover := patched TriplingClockThreeTree.p135 [18,45,311,323,331] 0x736b71c75ca4f33b5caaf17bcc6f32757293ccedcc6dcaaf17b7303c9af36b
theorem w135 : gSafe banned 38 38 q135 124351 165888=true := by decide +kernel
def q133 : NCover := .two q134 q135
theorem w133 : gSafe banned 38 38 q133 41407 82944=true := two w134 w135
def q136 : NCover := TriplingClockThreeTree.p136
theorem w136 : gSafe banned 38 38 q136 82879 82944=true := by decide +kernel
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
def q143 : NCover := TriplingClockThreeTree.p143
theorem w143 : gSafe banned 38 38 q143 127 20736=true := by decide +kernel
def q145 : NCover := TriplingClockThreeTree.p145
theorem w145 : gSafe banned 38 38 q145 10495 41472=true := by decide +kernel
def q147 : NCover := TriplingClockThreeTree.p147
theorem w147 : gSafe banned 38 38 q147 31231 124416=true := by decide +kernel
def q148 : NCover := TriplingClockThreeTree.p148
theorem w148 : gSafe banned 38 38 q148 72703 124416=true := by decide +kernel
def q149 : NCover := patched TriplingClockThreeTree.p149 [334] 0x6820e083a083820e820e08332b303dc0f7
theorem w149 : gSafe banned 38 38 q149 114175 124416=true := by decide +kernel
def q146 : NCover := .three q147 q148 q149
theorem w146 : gSafe banned 38 38 q146 31231 41472=true := three w147 w148 w149
def q144 : NCover := .two q145 q146
theorem w144 : gSafe banned 38 38 q144 10495 20736=true := two w145 w146
def q142 : NCover := .two q143 q144
theorem w142 : gSafe banned 38 38 q142 127 10368=true := two w143 w144
def q150 : NCover := TriplingClockThreeTree.p150
theorem w150 : gSafe banned 38 38 q150 5311 10368=true := by decide +kernel
def q141 : NCover := .two q142 q150
theorem w141 : gSafe banned 38 38 q141 127 5184=true := two w142 w150
def q151 : NCover := patched TriplingClockThreeTree.p151 [14,15] 0x1c63f18f
theorem w151 : gSafe banned 38 38 q151 2719 5184=true := by decide +kernel
def q140 : NCover := .two q141 q151
theorem w140 : gSafe banned 38 38 q140 127 2592=true := two w141 w151
def q152 : NCover := patched TriplingClockThreeTree.p152 [1,26] 0x4abbb18fc36f18f
theorem w152 : gSafe banned 38 38 q152 991 2592=true := by decide +kernel
def q153 : NCover := patched TriplingClockThreeTree.p153 [8,39] 0x1c63cabb
theorem w153 : gSafe banned 38 38 q153 1855 2592=true := by decide +kernel
def q139 : NCover := .three q140 q152 q153
theorem w139 : gSafe banned 38 38 q139 127 864=true := three w140 w152 w153
def q154 : NCover := TriplingClockThreeTree.p154
theorem w154 : gSafe banned 38 38 q154 559 864=true := by decide +kernel
def q138 : NCover := .two q139 q154
theorem w138 : gSafe banned 38 38 q138 127 432=true := two w139 w154
def q155 : NCover := patched TriplingClockThreeTree.p155 [60,62,156,164,165] 0x6af6fc27f09fc27f09fc27e70bfc5bc3670d9d4eed036ea83d0bba83eb1a3c68f1f3c68f1f3
theorem w155 : gSafe banned 38 38 q155 271 432=true := by decide +kernel
def q156 : NCover := patched TriplingClockThreeTree.p156 [13,48,50,51,52,54,56,120,212,225] 0x6c75ec75ebf4f1d7c75f1d7c75cabb2aeec85f2d7bd9d451b5146d451b5451b5451b451b55146d146d451b451b5451bce4c51b146c51b146c51b146c51b146c51b146c51b146c51ba947a51ec5ce947a51cbddc0f703de947a51ec75f1d7b1d7c75eb177c75f1d7c75f1d7
theorem w156 : gSafe banned 38 38 q156 415 432=true := by decide +kernel
def q137 : NCover := .three q138 q155 q156
theorem w137 : gSafe banned 38 38 q137 127 144=true := three w138 w155 w156
def q96 : NCover := .three q97 q98 q137
theorem w96 : gSafe banned 38 38 q96 31 48=true := three w97 w98 w137
def q157 : NCover := TriplingClockThreeTree.p157
theorem w157 : gSafe banned 38 38 q157 47 48=true := by decide +kernel
def q50 : NCover := .three q51 q96 q157
theorem w50 : gSafe banned 38 38 q50 15 16=true := three w51 w96 w157
def q39 : NCover := .two q40 q50
theorem w39 : gSafe banned 38 38 q39 7 8=true := two w40 w50
def q4 : NCover := .two q5 q39
theorem w4 : gSafe banned 38 38 q4 3 4=true := two w5 w39
def q158 : NCover := TriplingClockThreeTree.p158
theorem w158 : gSafe banned 38 38 q158 5 4=true := by decide +kernel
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

#print axioms certificate
#print axioms interval
#print axioms agreement
#print axioms collatz

end CollatzConjecture.TriplingEighteenProfilesTree
