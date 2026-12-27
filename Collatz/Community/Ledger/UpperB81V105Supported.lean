import Collatz.Community.Ledger.UpperB81V105T0
import Collatz.Community.Ledger.UpperB81V105T1
import Collatz.Community.Ledger.UpperB81V105T2
import Collatz.Community.Ledger.UpperB81V105T3
import Collatz.Community.Ledger.UpperB81V105T4
import Collatz.Community.Ledger.UpperB81V105T5
import Collatz.Community.Ledger.UpperB81V105C1
import Collatz.Community.Ledger.UpperB81V105C2
import Collatz.Community.Ledger.UpperB81V105C3
import Collatz.Community.Ledger.UpperB81V105C4
import Collatz.Community.Ledger.UpperB81V105C5
import Collatz.Community.Ledger.UpperB81V105C6
import Collatz.Community.Ledger.UpperB81V105C7
import Collatz.Community.Ledger.UpperB81V105C8
import Collatz.Community.Ledger.UpperB81V105C9
import Collatz.Community.Ledger.UpperB81V105C10
import Collatz.Community.Ledger.UpperB81V105C11
import Collatz.Community.Ledger.UpperB81V105C12
import Collatz.Community.Ledger.UpperB81V105C13
import Collatz.Community.Ledger.UpperB81V105C14
import Collatz.Community.Ledger.UpperB81V105C15
import Collatz.Community.Ledger.UpperB81V105C16
import Collatz.Community.Ledger.UpperB81V105C17
import Collatz.Community.Ledger.UpperB81V105C18
import Collatz.Community.Ledger.UpperB81V105C19
import Collatz.Community.Ledger.UpperB81V105C20
import Collatz.Community.Ledger.UpperB81V105C21
import Collatz.Community.Ledger.UpperB81V105C22
import Collatz.Community.Ledger.UpperB81V105C23
import Collatz.Community.Ledger.UpperB81V105C24
import Collatz.Community.Ledger.UpperB81V105C25
import Collatz.Community.Ledger.UpperB81V105C26
import Collatz.Community.Ledger.UpperB81V105C27
import Collatz.Community.Ledger.NativeUpperProfileSpend

/-! Original-price support on the upper H16 b81_42 gate-28 buyer for v = 105 mod 256:
`NativeProfileFlow.Supported (3262650918149458+4874877920083968*(105+256*w))` for every `w`.
Certificate: kelvinleung's row 1 of n-74c9e67115 (1764 helpers of `UpperB81V105Pool`, no tag-R
helper needed), re-derived as a 66507-leaf binary forest of depth 107 whose subtrees are checked in
`UpperB81V105T*`; this file joins them and applies `NativeProfileFlow.assemble`. -/
namespace CollatzConjecture.UpperB81V105Supported
open NativeProfileFlow (Ready ordinary)
open NativeUpperPathAPI (Tree upper value Wallet)
open Row314BinaryJoin (Result)
open UpperB81V105Pool (forms buyer eligible)
set_option maxRecDepth 200000
set_option maxHeartbeats 40000000
open UpperB81V105T0
open UpperB81V105T1
open UpperB81V105T2
open UpperB81V105T3
open UpperB81V105T4
open UpperB81V105T5
open UpperB81V105T6
open UpperB81V105T7
open UpperB81V105T8
open UpperB81V105T9
open UpperB81V105T10
open UpperB81V105T11
open UpperB81V105T12
open UpperB81V105T13
open UpperB81V105T14
open UpperB81V105T15
open UpperB81V105T16
open UpperB81V105T17
open UpperB81V105T18
open UpperB81V105T19
open UpperB81V105T20
open UpperB81V105T21
open UpperB81V105T22
open UpperB81V105T23
open UpperB81V105T24
open UpperB81V105T25
open UpperB81V105T26
open UpperB81V105T27
open UpperB81V105T28
open UpperB81V105T29
open UpperB81V105T30
open UpperB81V105T31
open UpperB81V105T32
open UpperB81V105T33
open UpperB81V105T34
open UpperB81V105T35
open UpperB81V105T36
open UpperB81V105T37
open UpperB81V105T38
open UpperB81V105T39
open UpperB81V105T40
open UpperB81V105T41
open UpperB81V105T42
open UpperB81V105T43
open UpperB81V105T44
open UpperB81V105T45
open UpperB81V105T46
open UpperB81V105T47
open UpperB81V105T48
open UpperB81V105T49
open UpperB81V105T50
open UpperB81V105T51
open UpperB81V105T52
open UpperB81V105T53
open UpperB81V105T54
open UpperB81V105T55
open UpperB81V105T56
open UpperB81V105T57
open UpperB81V105T58
open UpperB81V105T59
open UpperB81V105T60
open UpperB81V105T61
open UpperB81V105T62
open UpperB81V105T63
open UpperB81V105T64
open UpperB81V105T65
open UpperB81V105T66
open UpperB81V105T67
open UpperB81V105T68
open UpperB81V105T69
open UpperB81V105T70
open UpperB81V105T71
open UpperB81V105T72
open UpperB81V105T73
open UpperB81V105T74
open UpperB81V105T75
open UpperB81V105T76
open UpperB81V105T77
open UpperB81V105T78
open UpperB81V105T79
open UpperB81V105T80
open UpperB81V105T81
open UpperB81V105T82
open UpperB81V105T83
open UpperB81V105T84
open UpperB81V105T85
open UpperB81V105T86
open UpperB81V105T87
open UpperB81V105T88
open UpperB81V105T89
open UpperB81V105T90
open UpperB81V105T91
open UpperB81V105T92
open UpperB81V105T93
open UpperB81V105T94
open UpperB81V105T95
open UpperB81V105T96
open UpperB81V105T97
open UpperB81V105T98
open UpperB81V105T99
open UpperB81V105T100
open UpperB81V105T101
open UpperB81V105T102
open UpperB81V105T103
open UpperB81V105T104
open UpperB81V105T105
open UpperB81V105T106
open UpperB81V105T107
open UpperB81V105T108
open UpperB81V105T109
open UpperB81V105T110
open UpperB81V105T111
open UpperB81V105T112
open UpperB81V105T113
open UpperB81V105T114
open UpperB81V105T115
open UpperB81V105T116
open UpperB81V105T117
open UpperB81V105T118
open UpperB81V105T119
open UpperB81V105T120
open UpperB81V105T121
open UpperB81V105T122
open UpperB81V105T123
open UpperB81V105T124
open UpperB81V105T125
open UpperB81V105T126
open UpperB81V105T127
open UpperB81V105T128
open UpperB81V105T129
open UpperB81V105T130
open UpperB81V105T131
open UpperB81V105T132
open UpperB81V105T133
open UpperB81V105T134
open UpperB81V105T135
open UpperB81V105T136
open UpperB81V105T137

theorem verify_fork' {pool : Array NativeUpperPathAPI.Form}
    {f g : NativeUpperPathAPI.Form} {r h : ℕ} {l u : Tree}
    (hl : NativeUpperPathAPI.verify pool f g r (h + 1) l = true)
    (hu : NativeUpperPathAPI.verify pool f g (r + 2 ^ h) (h + 1) u = true) :
    NativeUpperPathAPI.verify pool f g r h (.fork l u) = true :=
  Bool.and_eq_true_iff.mpr ⟨hl, hu⟩

/-- 66507 dyadic leaves, maximum depth 107, sharded over the T* pieces. -/
def tree : Tree := (.fork (.fork t0 (.fork (.fork (.fork t1 (.fork (.fork (.fork t2 (.fork (.fork t3 (.fork (.fork (.fork (.fork (.fork t4 (.fork t5 (.fork t6 t7))) t8) t9) t10) (.fork (.fork t11 t12) t13))) (.fork t14 (.fork (.fork (.fork (.fork (.fork (.fork (.fork t15 (.fork t16 (.fork (.fork (.fork t17 (.fork (.fork t18 (.fork t19 (.fork (.fork t20 t21) t22))) t23)) (.fork t24 (.fork (.fork (.fork (.fork (.fork t25 (.fork (.fork (.fork t26 (.fork (.fork t27 (.fork t28 (.fork t29 (.fork t30 (.fork t31 (.fork (.fork (.fork t32 t33) t34) (.fork (.fork t35 (.fork t36 t37)) (.fork t38 (.fork t39 (.fork t40 t41)))))))))) t42)) (.fork (.fork (.fork t43 (.fork t44 (.fork (.fork t45 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork t46 (.fork (.fork t47 (.fork t48 (.fork t49 (.fork (.fork t50 (.fork (.fork (.fork t51 (.fork t52 t53)) t54) t55)) t56)))) t57)) t58) t59) t60) t61) t62) t63) (.fork t64 t65))) t66))) t67) (.fork (.fork t68 (.fork (.fork t69 t70) t71)) (.fork (.fork (.fork t72 (.fork (.fork (.fork t73 (.fork (.fork t74 t75) t76)) t77) t78)) t79) t80)))) t81)) t82) t83) t84) t85))) t86))) t87) (.fork t88 t89)) t90) t91) t92) t93)))) (.fork (.fork (.fork t94 t95) t96) (.fork t97 (.fork t98 (.fork (.fork t99 (.fork (.fork (.fork t100 (.fork t101 (.fork (.fork t102 t103) t104))) t105) t106)) t107))))) t108)) t109) (.fork (.fork (.fork (.fork (.fork (.fork (.fork t110 (.fork (.fork t111 (.fork (.fork t112 t113) t114)) t115)) t116) (.fork t117 (.fork t118 (.fork t119 t120)))) (.fork (.fork t121 (.fork (.fork t122 (.fork (.fork (.fork t123 t124) t125) t126)) t127)) t128)) t129) t130) (.fork t131 (.fork t132 (.fork t133 (.fork t134 (.fork t135 t136)))))))) t137)

theorem treeOK : NativeUpperPathAPI.verify forms.toArray buyer (upper buyer) 0 0 tree = true :=
  (verify_fork' (verify_fork' t0_ok (verify_fork' (verify_fork' (verify_fork' t1_ok (verify_fork' (verify_fork' (verify_fork' t2_ok (verify_fork' (verify_fork' t3_ok (verify_fork' (verify_fork' (verify_fork' (verify_fork' (verify_fork' t4_ok (verify_fork' t5_ok (verify_fork' t6_ok t7_ok))) t8_ok) t9_ok) t10_ok) (verify_fork' (verify_fork' t11_ok t12_ok) t13_ok))) (verify_fork' t14_ok (verify_fork' (verify_fork' (verify_fork' (verify_fork' (verify_fork' (verify_fork' (verify_fork' t15_ok (verify_fork' t16_ok (verify_fork' (verify_fork' (verify_fork' t17_ok (verify_fork' (verify_fork' t18_ok (verify_fork' t19_ok (verify_fork' (verify_fork' t20_ok t21_ok) t22_ok))) t23_ok)) (verify_fork' t24_ok (verify_fork' (verify_fork' (verify_fork' (verify_fork' (verify_fork' t25_ok (verify_fork' (verify_fork' (verify_fork' t26_ok (verify_fork' (verify_fork' t27_ok (verify_fork' t28_ok (verify_fork' t29_ok (verify_fork' t30_ok (verify_fork' t31_ok (verify_fork' (verify_fork' (verify_fork' t32_ok t33_ok) t34_ok) (verify_fork' (verify_fork' t35_ok (verify_fork' t36_ok t37_ok)) (verify_fork' t38_ok (verify_fork' t39_ok (verify_fork' t40_ok t41_ok)))))))))) t42_ok)) (verify_fork' (verify_fork' (verify_fork' t43_ok (verify_fork' t44_ok (verify_fork' (verify_fork' t45_ok (verify_fork' (verify_fork' (verify_fork' (verify_fork' (verify_fork' (verify_fork' (verify_fork' (verify_fork' t46_ok (verify_fork' (verify_fork' t47_ok (verify_fork' t48_ok (verify_fork' t49_ok (verify_fork' (verify_fork' t50_ok (verify_fork' (verify_fork' (verify_fork' t51_ok (verify_fork' t52_ok t53_ok)) t54_ok) t55_ok)) t56_ok)))) t57_ok)) t58_ok) t59_ok) t60_ok) t61_ok) t62_ok) t63_ok) (verify_fork' t64_ok t65_ok))) t66_ok))) t67_ok) (verify_fork' (verify_fork' t68_ok (verify_fork' (verify_fork' t69_ok t70_ok) t71_ok)) (verify_fork' (verify_fork' (verify_fork' t72_ok (verify_fork' (verify_fork' (verify_fork' t73_ok (verify_fork' (verify_fork' t74_ok t75_ok) t76_ok)) t77_ok) t78_ok)) t79_ok) t80_ok)))) t81_ok)) t82_ok) t83_ok) t84_ok) t85_ok))) t86_ok))) t87_ok) (verify_fork' t88_ok t89_ok)) t90_ok) t91_ok) t92_ok) t93_ok)))) (verify_fork' (verify_fork' (verify_fork' t94_ok t95_ok) t96_ok) (verify_fork' t97_ok (verify_fork' t98_ok (verify_fork' (verify_fork' t99_ok (verify_fork' (verify_fork' (verify_fork' t100_ok (verify_fork' t101_ok (verify_fork' (verify_fork' t102_ok t103_ok) t104_ok))) t105_ok) t106_ok)) t107_ok))))) t108_ok)) t109_ok) (verify_fork' (verify_fork' (verify_fork' (verify_fork' (verify_fork' (verify_fork' (verify_fork' t110_ok (verify_fork' (verify_fork' t111_ok (verify_fork' (verify_fork' t112_ok t113_ok) t114_ok)) t115_ok)) t116_ok) (verify_fork' t117_ok (verify_fork' t118_ok (verify_fork' t119_ok t120_ok)))) (verify_fork' (verify_fork' t121_ok (verify_fork' (verify_fork' t122_ok (verify_fork' (verify_fork' (verify_fork' t123_ok t124_ok) t125_ok) t126_ok)) t127_ok)) t128_ok)) t129_ok) t130_ok) (verify_fork' t131_ok (verify_fork' t132_ok (verify_fork' t133_ok (verify_fork' t134_ok (verify_fork' t135_ok t136_ok)))))))) t137_ok)

theorem graph {P H : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fund : ∀ x, H x → Wallet forms.toArray P x) :
    Result H (fun z => P (value buyer z)) (fun z => P (value (upper buyer) z)) 0 1 := by
  have h := NativeUpperPathAPI.sound inv fund treeOK
  first | exact h | simpa only [pow_zero] using h

theorem supported_value (w : ℕ) : NativeProfileFlow.Supported (value buyer w) :=
  NativeProfileFlow.assemble (fs := forms) (b := buyer)
    (by decide +kernel)
    eligible (fun inv fund => graph inv fund) w

/-- **`Supported` on the whole row**: `B(v)` for every `v = 105 + 256 w`. -/
theorem supported (w : ℕ) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (105 + 256 * w)) := by
  have e : 3262650918149458 + 4874877920083968 * (105 + 256 * w) = value buyer w := by
    simp only [value,buyer,UpperB81V105Pool.A,UpperB81V105Pool.S]; ring
  rw [e]
  exact supported_value w

open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion in
/-- The original-buyer transfer of `NativeUpperProfileSpend.support` on this row. -/
theorem transfer {h w : ℕ} (cb : Callback h)
    (deep : 65536 ∣ NativeUpperProfileSieve.E (Row314CommonRank.parent h))
    (hp : Row314CommonRank.parent h = 3262650918149458 + 4874877920083968 * (105 + 256 * w)) :
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P (Row314CommonRank.parent h) →
      ThreeLowPairRank.Q P (Row314CommonRank.parent h) :=
  NativeUpperProfileSpend.support cb deep (by rw [hp]; exact supported w)

end CollatzConjecture.UpperB81V105Supported

#print axioms CollatzConjecture.UpperB81V105Supported.treeOK
#print axioms CollatzConjecture.UpperB81V105Supported.supported
#print axioms CollatzConjecture.UpperB81V105Supported.transfer
