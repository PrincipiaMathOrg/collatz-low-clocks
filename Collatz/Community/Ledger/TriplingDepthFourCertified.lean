import Collatz.Community.Ledger.TriplingDepthFourIntervalA
import Collatz.Community.Ledger.TriplingDepthFourIntervalB
import Collatz.Community.Ledger.TriplingDepthFourIntervalC
import Collatz.Community.Ledger.TriplingDepthFourIntervalD
import Collatz.Community.Ledger.TriplingDepthFourIntervalE
import Collatz.Community.Ledger.TriplingDepthFourIntervalF
import Collatz.Community.Ledger.TriplingDepthFourIntervalG
import Collatz.Community.Ledger.TriplingDepthFourIntervalH
import Collatz.Community.Ledger.TriplingDepthFourIntervalI
import Collatz.Community.Ledger.TriplingClockTwoDepthFourReduction
namespace CollatzConjecture.TriplingDepthFourInterval
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe)
noncomputable def t13 : NCover := .three t14 t15 t16
theorem c13 : gSafe mask 38 38 t13 315 864 = true := triple c14 c15 c16
noncomputable def t11 : NCover := .three t12 t13 t17
theorem c11 : gSafe mask 38 38 t11 27 288 = true := triple c12 c13 c17
noncomputable def t10 : NCover := .two t11 t18
theorem c10 : gSafe mask 38 38 t10 27 144 = true := pair c11 c18
noncomputable def t19 : NCover := .three t20 t21 t22
theorem c19 : gSafe mask 38 38 t19 75 144 = true := triple c20 c21 c22
noncomputable def t27 : NCover := .three t28 t29 t30
theorem c27 : gSafe mask 38 38 t27 699 864 = true := triple c28 c29 c30
noncomputable def t25 : NCover := .two t26 t27
theorem c25 : gSafe mask 38 38 t25 267 432 = true := pair c26 c27
noncomputable def t23 : NCover := .three t24 t25 t31
theorem c23 : gSafe mask 38 38 t23 123 144 = true := triple c24 c25 c31
noncomputable def t9 : NCover := .three t10 t19 t23
theorem c9 : gSafe mask 38 38 t9 27 48 = true := triple c10 c19 c23
noncomputable def t33 : NCover := .three t34 t35 t36
theorem c33 : gSafe mask 38 38 t33 43 144 = true := triple c34 c35 c36
noncomputable def t32 : NCover := .three t33 t37 t38
theorem c32 : gSafe mask 38 38 t32 43 48 = true := triple c33 c37 c38
noncomputable def t7 : NCover := .three t8 t9 t32
theorem c7 : gSafe mask 38 38 t7 11 16 = true := triple c8 c9 c32
noncomputable def t5 : NCover := .two t6 t7
theorem c5 : gSafe mask 38 38 t5 3 8 = true := pair c6 c7
noncomputable def t42 : NCover := .three t43 t44 t45
theorem c42 : gSafe mask 38 38 t42 7 144 = true := triple c43 c44 c45
noncomputable def t41 : NCover := .three t42 t46 t47
theorem c41 : gSafe mask 38 38 t41 7 48 = true := triple c42 c46 c47
noncomputable def t40 : NCover := .three t41 t48 t49
theorem c40 : gSafe mask 38 38 t40 7 16 = true := triple c41 c48 c49
noncomputable def t54 : NCover := .three t55 t56 t57
theorem c54 : gSafe mask 38 38 t54 15 864 = true := triple c55 c56 c57
noncomputable def t53 : NCover := .three t54 t58 t59
theorem c53 : gSafe mask 38 38 t53 15 288 = true := triple c54 c58 c59
noncomputable def t61 : NCover := .two t62 t63
theorem c61 : gSafe mask 38 38 t61 159 864 = true := pair c62 c63
noncomputable def t64 : NCover := .three t65 t66 t67
theorem c64 : gSafe mask 38 38 t64 447 864 = true := triple c65 c66 c67
noncomputable def t68 : NCover := .three t69 t70 t71
theorem c68 : gSafe mask 38 38 t68 735 864 = true := triple c69 c70 c71
noncomputable def t60 : NCover := .three t61 t64 t68
theorem c60 : gSafe mask 38 38 t60 159 288 = true := triple c61 c64 c68
noncomputable def t52 : NCover := .two t53 t60
theorem c52 : gSafe mask 38 38 t52 15 144 = true := pair c53 c60
noncomputable def t73 : NCover := .three t74 t75 t76
theorem c73 : gSafe mask 38 38 t73 63 432 = true := triple c74 c75 c76
noncomputable def t79 : NCover := .two t80 t81
theorem c79 : gSafe mask 38 38 t79 639 864 = true := pair c80 c81
noncomputable def t77 : NCover := .two t78 t79
theorem c77 : gSafe mask 38 38 t77 207 432 = true := pair c78 c79
noncomputable def t85 : NCover := .two t86 t87
theorem c85 : gSafe mask 38 38 t85 1215 2592 = true := pair c86 c87
noncomputable def t83 : NCover := .three t84 t85 t88
theorem c83 : gSafe mask 38 38 t83 351 864 = true := triple c84 c85 c88
noncomputable def t82 : NCover := .two t83 t89
theorem c82 : gSafe mask 38 38 t82 351 432 = true := pair c83 c89
noncomputable def t72 : NCover := .three t73 t77 t82
theorem c72 : gSafe mask 38 38 t72 63 144 = true := triple c73 c77 c82
noncomputable def t92 : NCover := .three t93 t94 t95
theorem c92 : gSafe mask 38 38 t92 255 288 = true := triple c93 c94 c95
noncomputable def t90 : NCover := .two t91 t92
theorem c90 : gSafe mask 38 38 t90 111 144 = true := pair c91 c92
noncomputable def t51 : NCover := .three t52 t72 t90
theorem c51 : gSafe mask 38 38 t51 15 48 = true := triple c52 c72 c90
noncomputable def t102 : NCover := .two t103 t104
theorem c102 : gSafe mask 38 38 t102 1375 2592 = true := pair c103 c104
noncomputable def t100 : NCover := .two t101 t102
theorem c100 : gSafe mask 38 38 t100 79 1296 = true := pair c101 c102
noncomputable def t99 : NCover := .three t100 t105 t106
theorem c99 : gSafe mask 38 38 t99 79 432 = true := triple c100 c105 c106
noncomputable def t111 : NCover := .two t112 t113
theorem c111 : gSafe mask 38 38 t111 1087 2592 = true := pair c112 c113
noncomputable def t110 : NCover := .two t111 t114
theorem c110 : gSafe mask 38 38 t110 1087 1296 = true := pair c111 c114
noncomputable def t107 : NCover := .three t108 t109 t110
theorem c107 : gSafe mask 38 38 t107 223 432 = true := triple c108 c109 c110
noncomputable def t118 : NCover := .two t119 t120
theorem c118 : gSafe mask 38 38 t118 799 2592 = true := pair c119 c120
noncomputable def t117 : NCover := .two t118 t121
theorem c117 : gSafe mask 38 38 t117 799 1296 = true := pair c118 c121
noncomputable def t133 : NCover := .two t134 t135
theorem c133 : gSafe mask 38 38 t133 41407 82944 = true := pair c134 c135
noncomputable def t132 : NCover := .two t133 t136
theorem c132 : gSafe mask 38 38 t132 41407 41472 = true := pair c133 c136
noncomputable def t130 : NCover := .two t131 t132
theorem c130 : gSafe mask 38 38 t130 20671 20736 = true := pair c131 c132
noncomputable def t128 : NCover := .two t129 t130
theorem c128 : gSafe mask 38 38 t128 10303 10368 = true := pair c129 c130
noncomputable def t126 : NCover := .two t127 t128
theorem c126 : gSafe mask 38 38 t126 5119 5184 = true := pair c127 c128
noncomputable def t124 : NCover := .two t125 t126
theorem c124 : gSafe mask 38 38 t124 2527 2592 = true := pair c125 c126
noncomputable def t122 : NCover := .two t123 t124
theorem c122 : gSafe mask 38 38 t122 1231 1296 = true := pair c123 c124
noncomputable def t115 : NCover := .three t116 t117 t122
theorem c115 : gSafe mask 38 38 t115 367 432 = true := triple c116 c117 c122
noncomputable def t98 : NCover := .three t99 t107 t115
theorem c98 : gSafe mask 38 38 t98 79 144 = true := triple c99 c107 c115
noncomputable def t146 : NCover := .three t147 t148 t149
theorem c146 : gSafe mask 38 38 t146 31231 41472 = true := triple c147 c148 c149
noncomputable def t144 : NCover := .two t145 t146
theorem c144 : gSafe mask 38 38 t144 10495 20736 = true := pair c145 c146
noncomputable def t142 : NCover := .two t143 t144
theorem c142 : gSafe mask 38 38 t142 127 10368 = true := pair c143 c144
noncomputable def t141 : NCover := .two t142 t150
theorem c141 : gSafe mask 38 38 t141 127 5184 = true := pair c142 c150
noncomputable def t140 : NCover := .two t141 t151
theorem c140 : gSafe mask 38 38 t140 127 2592 = true := pair c141 c151
noncomputable def t139 : NCover := .three t140 t152 t153
theorem c139 : gSafe mask 38 38 t139 127 864 = true := triple c140 c152 c153
noncomputable def t138 : NCover := .two t139 t154
theorem c138 : gSafe mask 38 38 t138 127 432 = true := pair c139 c154
noncomputable def t137 : NCover := .three t138 t155 t156
theorem c137 : gSafe mask 38 38 t137 127 144 = true := triple c138 c155 c156
noncomputable def t96 : NCover := .three t97 t98 t137
theorem c96 : gSafe mask 38 38 t96 31 48 = true := triple c97 c98 c137
noncomputable def t50 : NCover := .three t51 t96 t157
theorem c50 : gSafe mask 38 38 t50 15 16 = true := triple c51 c96 c157
noncomputable def t39 : NCover := .two t40 t50
theorem c39 : gSafe mask 38 38 t39 7 8 = true := pair c40 c50
noncomputable def t4 : NCover := .two t5 t39
theorem c4 : gSafe mask 38 38 t4 3 4 = true := pair c5 c39
noncomputable def t3 : NCover := .two t4 t158
theorem c3 : gSafe mask 38 38 t3 3 2 = true := pair c4 c158
noncomputable def t1 : NCover := .two t2 t3
theorem c1 : gSafe mask 38 38 t1 2 1 = true := pair c2 c3

/-- Every admitted parent divisible by sixteen is charged at the ten-mark rank
(from the TwelveProfiles packet, JRPhysical). -/
theorem parent_of_sixteen {P : ℕ → Prop} (cert : TriplingClockTwoDepthFour.Certified)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ} (pos : 0 < B) (adm : B % 9 = 1)
    (divides : 16 ∣ B) (below : TriplingAgreementBelowWith TriplingClockTwoDepthFour.rank P B) :
    P B ↔ P (9*B-1) := by
  have residue : B % 144 = 64 := by
    obtain ⟨k,rfl⟩ := divides
    omega
  have closed : ¬TriplingClockTwoDepthFour.Free B := fun h => h (144,64) (by decide +kernel) residue
  obtain ⟨t,good⟩ := cert
  exact TriplingLowClockRank.charged hp pos (TriplingChargedClassRank.rank_charged closed).ge
    (fun _ pn fee => TriplingChargedClassRank.interval_of good hp
      (TriplingChargedClassRank.prices TriplingClockTwoDepthFour.marks) below pn fee)

/-- Both clock-two depth-four phases (D = 6, 7) at every positive physical cofactor. -/
theorem depth_four_rows {P : ℕ → Prop} (cert : TriplingClockTwoDepthFour.Certified)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {D u v : ℕ} (phase : D=6 ∨ D=7)
    (ou : Odd u) (ov : Odd v) (adm : (2^4*u)%9=1) (eqn : 3^D*u=1+2^2*v)
    (below : TriplingAgreementBelowWith TriplingClockTwoDepthFour.rank P (2^4*u)) : P u ↔ P v := by
  have actual : triplingFiniteUpperPhase 4 u = D := by
    rcases phase with rfl | rfl <;> unfold triplingFiniteUpperPhase <;> split <;> omega
  have params : TriplingFiniteUpperParameters (2^4*u) 4 u 2 v :=
    ⟨by decide,rfl,ou,by decide,ov,by simpa only [actual] using eqn⟩
  exact (triplingFiniteUpper_comparison hp params).mp
    (parent_of_sixteen cert hp (Nat.mul_pos (by decide) ou.pos) adm ⟨u,rfl⟩ below)

/-- The ten-mark interval certificate: every n ≥ 2 is covered at the original 38 budget. -/
theorem certified : TriplingClockTwoDepthFour.Certified := ⟨t1, c1⟩

/-- Only the twelve remaining original-parent callbacks stand between this rank and Collatz. -/
theorem collatz_of_twelve (low : TriplingClockTwoDepthFour.Remaining ReachesOne)
    (n : ℕ) (pos : 0 < n) : ReachesOne n :=
  TriplingClockTwoDepthFour.collatz certified low n pos

/-- Both clock-two depth-four rows (2;4,6) and (2;4,7), under original Below at 2^4*u. -/
theorem both_original_rows {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {D u v : ℕ} (phase : D=6 ∨ D=7) (ou : Odd u) (ov : Odd v)
    (adm : (2^4*u)%9=1) (shape : 3^D*u = 1+2^2*v)
    (below : TriplingAgreementBelowWith TriplingClockTwoDepthFour.rank P (2^4*u)) : P u ↔ P v :=
  depth_four_rows certified hp phase ou ov adm shape below

#print axioms certified
#print axioms collatz_of_twelve
#print axioms both_original_rows
end CollatzConjecture.TriplingDepthFourInterval
