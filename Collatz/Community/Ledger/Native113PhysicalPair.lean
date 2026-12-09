import Collatz.Community.Ledger.Native113PhysicalData
import Collatz.Community.Ledger.Native113PhysicalRows01
import Collatz.Community.Ledger.Native113PhysicalRows02
import Collatz.Community.Ledger.Native113PhysicalRows03
import Collatz.Community.Ledger.Native113PhysicalRows04
import Collatz.Community.Ledger.Native113PhysicalRows05
import Collatz.Community.Ledger.Native113PhysicalRows06
import Collatz.Community.Ledger.Native113PhysicalRows07
import Collatz.Community.Ledger.Native113PhysicalTheoryB
import Collatz.Community.Ledger.PairPotentialGrowth
import Collatz.Community.Ledger.Uniform169Bridge
import Collatz.Community.Ledger.Native113RiseRows

/-! Native113 integration bundle, GPT-6.1-Sol.
Original C4/row/physical/profile/marked/lattice authors retain all credit.
Only imports and outer section/module boundaries are reorganized; each
original declaration/proof body is retained unchanged and separately hashed.
This changes no mathematical hypothesis, definition, finite data or checker.
Final canonical server checks, not this source generation, establish validity.
-/

set_option Elab.async false

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.FastEndpointAllCuts
section
namespace CollatzConjecture.FastEndpointFinite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem allRows (i j : Fin 32) : checkRow i j=true := by
  fin_cases i <;> fin_cases j
  · exact r0_0
  · exact r0_1
  · exact r0_2
  · exact r0_3
  · exact r0_4
  · exact r0_5
  · exact r0_6
  · exact r0_7
  · exact r0_8
  · exact r0_9
  · exact r0_10
  · exact r0_11
  · exact r0_12
  · exact r0_13
  · exact r0_14
  · exact r0_15
  · exact r0_16
  · exact r0_17
  · exact r0_18
  · exact r0_19
  · exact r0_20
  · exact r0_21
  · exact r0_22
  · exact r0_23
  · exact r0_24
  · exact r0_25
  · exact r0_26
  · exact r0_27
  · exact r0_28
  · exact r0_29
  · exact r0_30
  · exact r0_31
  · exact r1_0
  · exact r1_1
  · exact r1_2
  · exact r1_3
  · exact r1_4
  · exact r1_5
  · exact r1_6
  · exact r1_7
  · exact r1_8
  · exact r1_9
  · exact r1_10
  · exact r1_11
  · exact r1_12
  · exact r1_13
  · exact r1_14
  · exact r1_15
  · exact r1_16
  · exact r1_17
  · exact r1_18
  · exact r1_19
  · exact r1_20
  · exact r1_21
  · exact r1_22
  · exact r1_23
  · exact r1_24
  · exact r1_25
  · exact r1_26
  · exact r1_27
  · exact r1_28
  · exact r1_29
  · exact r1_30
  · exact r1_31
  · exact r2_0
  · exact r2_1
  · exact r2_2
  · exact r2_3
  · exact r2_4
  · exact r2_5
  · exact r2_6
  · exact r2_7
  · exact r2_8
  · exact r2_9
  · exact r2_10
  · exact r2_11
  · exact r2_12
  · exact r2_13
  · exact r2_14
  · exact r2_15
  · exact r2_16
  · exact r2_17
  · exact r2_18
  · exact r2_19
  · exact r2_20
  · exact r2_21
  · exact r2_22
  · exact r2_23
  · exact r2_24
  · exact r2_25
  · exact r2_26
  · exact r2_27
  · exact r2_28
  · exact r2_29
  · exact r2_30
  · exact r2_31
  · exact r3_0
  · exact r3_1
  · exact r3_2
  · exact r3_3
  · exact r3_4
  · exact r3_5
  · exact r3_6
  · exact r3_7
  · exact r3_8
  · exact r3_9
  · exact r3_10
  · exact r3_11
  · exact r3_12
  · exact r3_13
  · exact r3_14
  · exact r3_15
  · exact r3_16
  · exact r3_17
  · exact r3_18
  · exact r3_19
  · exact r3_20
  · exact r3_21
  · exact r3_22
  · exact r3_23
  · exact r3_24
  · exact r3_25
  · exact r3_26
  · exact r3_27
  · exact r3_28
  · exact r3_29
  · exact r3_30
  · exact r3_31
  · exact r4_0
  · exact r4_1
  · exact r4_2
  · exact r4_3
  · exact r4_4
  · exact r4_5
  · exact r4_6
  · exact r4_7
  · exact r4_8
  · exact r4_9
  · exact r4_10
  · exact r4_11
  · exact r4_12
  · exact r4_13
  · exact r4_14
  · exact r4_15
  · exact r4_16
  · exact r4_17
  · exact r4_18
  · exact r4_19
  · exact r4_20
  · exact r4_21
  · exact r4_22
  · exact r4_23
  · exact r4_24
  · exact r4_25
  · exact r4_26
  · exact r4_27
  · exact r4_28
  · exact r4_29
  · exact r4_30
  · exact r4_31
  · exact r5_0
  · exact r5_1
  · exact r5_2
  · exact r5_3
  · exact r5_4
  · exact r5_5
  · exact r5_6
  · exact r5_7
  · exact r5_8
  · exact r5_9
  · exact r5_10
  · exact r5_11
  · exact r5_12
  · exact r5_13
  · exact r5_14
  · exact r5_15
  · exact r5_16
  · exact r5_17
  · exact r5_18
  · exact r5_19
  · exact r5_20
  · exact r5_21
  · exact r5_22
  · exact r5_23
  · exact r5_24
  · exact r5_25
  · exact r5_26
  · exact r5_27
  · exact r5_28
  · exact r5_29
  · exact r5_30
  · exact r5_31
  · exact r6_0
  · exact r6_1
  · exact r6_2
  · exact r6_3
  · exact r6_4
  · exact r6_5
  · exact r6_6
  · exact r6_7
  · exact r6_8
  · exact r6_9
  · exact r6_10
  · exact r6_11
  · exact r6_12
  · exact r6_13
  · exact r6_14
  · exact r6_15
  · exact r6_16
  · exact r6_17
  · exact r6_18
  · exact r6_19
  · exact r6_20
  · exact r6_21
  · exact r6_22
  · exact r6_23
  · exact r6_24
  · exact r6_25
  · exact r6_26
  · exact r6_27
  · exact r6_28
  · exact r6_29
  · exact r6_30
  · exact r6_31
  · exact r7_0
  · exact r7_1
  · exact r7_2
  · exact r7_3
  · exact r7_4
  · exact r7_5
  · exact r7_6
  · exact r7_7
  · exact r7_8
  · exact r7_9
  · exact r7_10
  · exact r7_11
  · exact r7_12
  · exact r7_13
  · exact r7_14
  · exact r7_15
  · exact r7_16
  · exact r7_17
  · exact r7_18
  · exact r7_19
  · exact r7_20
  · exact r7_21
  · exact r7_22
  · exact r7_23
  · exact r7_24
  · exact r7_25
  · exact r7_26
  · exact r7_27
  · exact r7_28
  · exact r7_29
  · exact r7_30
  · exact r7_31
  · exact r8_0
  · exact r8_1
  · exact r8_2
  · exact r8_3
  · exact r8_4
  · exact r8_5
  · exact r8_6
  · exact r8_7
  · exact r8_8
  · exact r8_9
  · exact r8_10
  · exact r8_11
  · exact r8_12
  · exact r8_13
  · exact r8_14
  · exact r8_15
  · exact r8_16
  · exact r8_17
  · exact r8_18
  · exact r8_19
  · exact r8_20
  · exact r8_21
  · exact r8_22
  · exact r8_23
  · exact r8_24
  · exact r8_25
  · exact r8_26
  · exact r8_27
  · exact r8_28
  · exact r8_29
  · exact r8_30
  · exact r8_31
  · exact r9_0
  · exact r9_1
  · exact r9_2
  · exact r9_3
  · exact r9_4
  · exact r9_5
  · exact r9_6
  · exact r9_7
  · exact r9_8
  · exact r9_9
  · exact r9_10
  · exact r9_11
  · exact r9_12
  · exact r9_13
  · exact r9_14
  · exact r9_15
  · exact r9_16
  · exact r9_17
  · exact r9_18
  · exact r9_19
  · exact r9_20
  · exact r9_21
  · exact r9_22
  · exact r9_23
  · exact r9_24
  · exact r9_25
  · exact r9_26
  · exact r9_27
  · exact r9_28
  · exact r9_29
  · exact r9_30
  · exact r9_31
  · exact r10_0
  · exact r10_1
  · exact r10_2
  · exact r10_3
  · exact r10_4
  · exact r10_5
  · exact r10_6
  · exact r10_7
  · exact r10_8
  · exact r10_9
  · exact r10_10
  · exact r10_11
  · exact r10_12
  · exact r10_13
  · exact r10_14
  · exact r10_15
  · exact r10_16
  · exact r10_17
  · exact r10_18
  · exact r10_19
  · exact r10_20
  · exact r10_21
  · exact r10_22
  · exact r10_23
  · exact r10_24
  · exact r10_25
  · exact r10_26
  · exact r10_27
  · exact r10_28
  · exact r10_29
  · exact r10_30
  · exact r10_31
  · exact r11_0
  · exact r11_1
  · exact r11_2
  · exact r11_3
  · exact r11_4
  · exact r11_5
  · exact r11_6
  · exact r11_7
  · exact r11_8
  · exact r11_9
  · exact r11_10
  · exact r11_11
  · exact r11_12
  · exact r11_13
  · exact r11_14
  · exact r11_15
  · exact r11_16
  · exact r11_17
  · exact r11_18
  · exact r11_19
  · exact r11_20
  · exact r11_21
  · exact r11_22
  · exact r11_23
  · exact r11_24
  · exact r11_25
  · exact r11_26
  · exact r11_27
  · exact r11_28
  · exact r11_29
  · exact r11_30
  · exact r11_31
  · exact r12_0
  · exact r12_1
  · exact r12_2
  · exact r12_3
  · exact r12_4
  · exact r12_5
  · exact r12_6
  · exact r12_7
  · exact r12_8
  · exact r12_9
  · exact r12_10
  · exact r12_11
  · exact r12_12
  · exact r12_13
  · exact r12_14
  · exact r12_15
  · exact r12_16
  · exact r12_17
  · exact r12_18
  · exact r12_19
  · exact r12_20
  · exact r12_21
  · exact r12_22
  · exact r12_23
  · exact r12_24
  · exact r12_25
  · exact r12_26
  · exact r12_27
  · exact r12_28
  · exact r12_29
  · exact r12_30
  · exact r12_31
  · exact r13_0
  · exact r13_1
  · exact r13_2
  · exact r13_3
  · exact r13_4
  · exact r13_5
  · exact r13_6
  · exact r13_7
  · exact r13_8
  · exact r13_9
  · exact r13_10
  · exact r13_11
  · exact r13_12
  · exact r13_13
  · exact r13_14
  · exact r13_15
  · exact r13_16
  · exact r13_17
  · exact r13_18
  · exact r13_19
  · exact r13_20
  · exact r13_21
  · exact r13_22
  · exact r13_23
  · exact r13_24
  · exact r13_25
  · exact r13_26
  · exact r13_27
  · exact r13_28
  · exact r13_29
  · exact r13_30
  · exact r13_31
  · exact r14_0
  · exact r14_1
  · exact r14_2
  · exact r14_3
  · exact r14_4
  · exact r14_5
  · exact r14_6
  · exact r14_7
  · exact r14_8
  · exact r14_9
  · exact r14_10
  · exact r14_11
  · exact r14_12
  · exact r14_13
  · exact r14_14
  · exact r14_15
  · exact r14_16
  · exact r14_17
  · exact r14_18
  · exact r14_19
  · exact r14_20
  · exact r14_21
  · exact r14_22
  · exact r14_23
  · exact r14_24
  · exact r14_25
  · exact r14_26
  · exact r14_27
  · exact r14_28
  · exact r14_29
  · exact r14_30
  · exact r14_31
  · exact r15_0
  · exact r15_1
  · exact r15_2
  · exact r15_3
  · exact r15_4
  · exact r15_5
  · exact r15_6
  · exact r15_7
  · exact r15_8
  · exact r15_9
  · exact r15_10
  · exact r15_11
  · exact r15_12
  · exact r15_13
  · exact r15_14
  · exact r15_15
  · exact r15_16
  · exact r15_17
  · exact r15_18
  · exact r15_19
  · exact r15_20
  · exact r15_21
  · exact r15_22
  · exact r15_23
  · exact r15_24
  · exact r15_25
  · exact r15_26
  · exact r15_27
  · exact r15_28
  · exact r15_29
  · exact r15_30
  · exact r15_31
  · exact r16_0
  · exact r16_1
  · exact r16_2
  · exact r16_3
  · exact r16_4
  · exact r16_5
  · exact r16_6
  · exact r16_7
  · exact r16_8
  · exact r16_9
  · exact r16_10
  · exact r16_11
  · exact r16_12
  · exact r16_13
  · exact r16_14
  · exact r16_15
  · exact r16_16
  · exact r16_17
  · exact r16_18
  · exact r16_19
  · exact r16_20
  · exact r16_21
  · exact r16_22
  · exact r16_23
  · exact r16_24
  · exact r16_25
  · exact r16_26
  · exact r16_27
  · exact r16_28
  · exact r16_29
  · exact r16_30
  · exact r16_31
  · exact r17_0
  · exact r17_1
  · exact r17_2
  · exact r17_3
  · exact r17_4
  · exact r17_5
  · exact r17_6
  · exact r17_7
  · exact r17_8
  · exact r17_9
  · exact r17_10
  · exact r17_11
  · exact r17_12
  · exact r17_13
  · exact r17_14
  · exact r17_15
  · exact r17_16
  · exact r17_17
  · exact r17_18
  · exact r17_19
  · exact r17_20
  · exact r17_21
  · exact r17_22
  · exact r17_23
  · exact r17_24
  · exact r17_25
  · exact r17_26
  · exact r17_27
  · exact r17_28
  · exact r17_29
  · exact r17_30
  · exact r17_31
  · exact r18_0
  · exact r18_1
  · exact r18_2
  · exact r18_3
  · exact r18_4
  · exact r18_5
  · exact r18_6
  · exact r18_7
  · exact r18_8
  · exact r18_9
  · exact r18_10
  · exact r18_11
  · exact r18_12
  · exact r18_13
  · exact r18_14
  · exact r18_15
  · exact r18_16
  · exact r18_17
  · exact r18_18
  · exact r18_19
  · exact r18_20
  · exact r18_21
  · exact r18_22
  · exact r18_23
  · exact r18_24
  · exact r18_25
  · exact r18_26
  · exact r18_27
  · exact r18_28
  · exact r18_29
  · exact r18_30
  · exact r18_31
  · exact r19_0
  · exact r19_1
  · exact r19_2
  · exact r19_3
  · exact r19_4
  · exact r19_5
  · exact r19_6
  · exact r19_7
  · exact r19_8
  · exact r19_9
  · exact r19_10
  · exact r19_11
  · exact r19_12
  · exact r19_13
  · exact r19_14
  · exact r19_15
  · exact r19_16
  · exact r19_17
  · exact r19_18
  · exact r19_19
  · exact r19_20
  · exact r19_21
  · exact r19_22
  · exact r19_23
  · exact r19_24
  · exact r19_25
  · exact r19_26
  · exact r19_27
  · exact r19_28
  · exact r19_29
  · exact r19_30
  · exact r19_31
  · exact r20_0
  · exact r20_1
  · exact r20_2
  · exact r20_3
  · exact r20_4
  · exact r20_5
  · exact r20_6
  · exact r20_7
  · exact r20_8
  · exact r20_9
  · exact r20_10
  · exact r20_11
  · exact r20_12
  · exact r20_13
  · exact r20_14
  · exact r20_15
  · exact r20_16
  · exact r20_17
  · exact r20_18
  · exact r20_19
  · exact r20_20
  · exact r20_21
  · exact r20_22
  · exact r20_23
  · exact r20_24
  · exact r20_25
  · exact r20_26
  · exact r20_27
  · exact r20_28
  · exact r20_29
  · exact r20_30
  · exact r20_31
  · exact r21_0
  · exact r21_1
  · exact r21_2
  · exact r21_3
  · exact r21_4
  · exact r21_5
  · exact r21_6
  · exact r21_7
  · exact r21_8
  · exact r21_9
  · exact r21_10
  · exact r21_11
  · exact r21_12
  · exact r21_13
  · exact r21_14
  · exact r21_15
  · exact r21_16
  · exact r21_17
  · exact r21_18
  · exact r21_19
  · exact r21_20
  · exact r21_21
  · exact r21_22
  · exact r21_23
  · exact r21_24
  · exact r21_25
  · exact r21_26
  · exact r21_27
  · exact r21_28
  · exact r21_29
  · exact r21_30
  · exact r21_31
  · exact r22_0
  · exact r22_1
  · exact r22_2
  · exact r22_3
  · exact r22_4
  · exact r22_5
  · exact r22_6
  · exact r22_7
  · exact r22_8
  · exact r22_9
  · exact r22_10
  · exact r22_11
  · exact r22_12
  · exact r22_13
  · exact r22_14
  · exact r22_15
  · exact r22_16
  · exact r22_17
  · exact r22_18
  · exact r22_19
  · exact r22_20
  · exact r22_21
  · exact r22_22
  · exact r22_23
  · exact r22_24
  · exact r22_25
  · exact r22_26
  · exact r22_27
  · exact r22_28
  · exact r22_29
  · exact r22_30
  · exact r22_31
  · exact r23_0
  · exact r23_1
  · exact r23_2
  · exact r23_3
  · exact r23_4
  · exact r23_5
  · exact r23_6
  · exact r23_7
  · exact r23_8
  · exact r23_9
  · exact r23_10
  · exact r23_11
  · exact r23_12
  · exact r23_13
  · exact r23_14
  · exact r23_15
  · exact r23_16
  · exact r23_17
  · exact r23_18
  · exact r23_19
  · exact r23_20
  · exact r23_21
  · exact r23_22
  · exact r23_23
  · exact r23_24
  · exact r23_25
  · exact r23_26
  · exact r23_27
  · exact r23_28
  · exact r23_29
  · exact r23_30
  · exact r23_31
  · exact r24_0
  · exact r24_1
  · exact r24_2
  · exact r24_3
  · exact r24_4
  · exact r24_5
  · exact r24_6
  · exact r24_7
  · exact r24_8
  · exact r24_9
  · exact r24_10
  · exact r24_11
  · exact r24_12
  · exact r24_13
  · exact r24_14
  · exact r24_15
  · exact r24_16
  · exact r24_17
  · exact r24_18
  · exact r24_19
  · exact r24_20
  · exact r24_21
  · exact r24_22
  · exact r24_23
  · exact r24_24
  · exact r24_25
  · exact r24_26
  · exact r24_27
  · exact r24_28
  · exact r24_29
  · exact r24_30
  · exact r24_31
  · exact r25_0
  · exact r25_1
  · exact r25_2
  · exact r25_3
  · exact r25_4
  · exact r25_5
  · exact r25_6
  · exact r25_7
  · exact r25_8
  · exact r25_9
  · exact r25_10
  · exact r25_11
  · exact r25_12
  · exact r25_13
  · exact r25_14
  · exact r25_15
  · exact r25_16
  · exact r25_17
  · exact r25_18
  · exact r25_19
  · exact r25_20
  · exact r25_21
  · exact r25_22
  · exact r25_23
  · exact r25_24
  · exact r25_25
  · exact r25_26
  · exact r25_27
  · exact r25_28
  · exact r25_29
  · exact r25_30
  · exact r25_31
  · exact r26_0
  · exact r26_1
  · exact r26_2
  · exact r26_3
  · exact r26_4
  · exact r26_5
  · exact r26_6
  · exact r26_7
  · exact r26_8
  · exact r26_9
  · exact r26_10
  · exact r26_11
  · exact r26_12
  · exact r26_13
  · exact r26_14
  · exact r26_15
  · exact r26_16
  · exact r26_17
  · exact r26_18
  · exact r26_19
  · exact r26_20
  · exact r26_21
  · exact r26_22
  · exact r26_23
  · exact r26_24
  · exact r26_25
  · exact r26_26
  · exact r26_27
  · exact r26_28
  · exact r26_29
  · exact r26_30
  · exact r26_31
  · exact r27_0
  · exact r27_1
  · exact r27_2
  · exact r27_3
  · exact r27_4
  · exact r27_5
  · exact r27_6
  · exact r27_7
  · exact r27_8
  · exact r27_9
  · exact r27_10
  · exact r27_11
  · exact r27_12
  · exact r27_13
  · exact r27_14
  · exact r27_15
  · exact r27_16
  · exact r27_17
  · exact r27_18
  · exact r27_19
  · exact r27_20
  · exact r27_21
  · exact r27_22
  · exact r27_23
  · exact r27_24
  · exact r27_25
  · exact r27_26
  · exact r27_27
  · exact r27_28
  · exact r27_29
  · exact r27_30
  · exact r27_31
  · exact r28_0
  · exact r28_1
  · exact r28_2
  · exact r28_3
  · exact r28_4
  · exact r28_5
  · exact r28_6
  · exact r28_7
  · exact r28_8
  · exact r28_9
  · exact r28_10
  · exact r28_11
  · exact r28_12
  · exact r28_13
  · exact r28_14
  · exact r28_15
  · exact r28_16
  · exact r28_17
  · exact r28_18
  · exact r28_19
  · exact r28_20
  · exact r28_21
  · exact r28_22
  · exact r28_23
  · exact r28_24
  · exact r28_25
  · exact r28_26
  · exact r28_27
  · exact r28_28
  · exact r28_29
  · exact r28_30
  · exact r28_31
  · exact r29_0
  · exact r29_1
  · exact r29_2
  · exact r29_3
  · exact r29_4
  · exact r29_5
  · exact r29_6
  · exact r29_7
  · exact r29_8
  · exact r29_9
  · exact r29_10
  · exact r29_11
  · exact r29_12
  · exact r29_13
  · exact r29_14
  · exact r29_15
  · exact r29_16
  · exact r29_17
  · exact r29_18
  · exact r29_19
  · exact r29_20
  · exact r29_21
  · exact r29_22
  · exact r29_23
  · exact r29_24
  · exact r29_25
  · exact r29_26
  · exact r29_27
  · exact r29_28
  · exact r29_29
  · exact r29_30
  · exact r29_31
  · exact r30_0
  · exact r30_1
  · exact r30_2
  · exact r30_3
  · exact r30_4
  · exact r30_5
  · exact r30_6
  · exact r30_7
  · exact r30_8
  · exact r30_9
  · exact r30_10
  · exact r30_11
  · exact r30_12
  · exact r30_13
  · exact r30_14
  · exact r30_15
  · exact r30_16
  · exact r30_17
  · exact r30_18
  · exact r30_19
  · exact r30_20
  · exact r30_21
  · exact r30_22
  · exact r30_23
  · exact r30_24
  · exact r30_25
  · exact r30_26
  · exact r30_27
  · exact r30_28
  · exact r30_29
  · exact r30_30
  · exact r30_31
  · exact r31_0
  · exact r31_1
  · exact r31_2
  · exact r31_3
  · exact r31_4
  · exact r31_5
  · exact r31_6
  · exact r31_7
  · exact r31_8
  · exact r31_9
  · exact r31_10
  · exact r31_11
  · exact r31_12
  · exact r31_13
  · exact r31_14
  · exact r31_15
  · exact r31_16
  · exact r31_17
  · exact r31_18
  · exact r31_19
  · exact r31_20
  · exact r31_21
  · exact r31_22
  · exact r31_23
  · exact r31_24
  · exact r31_25
  · exact r31_26
  · exact r31_27
  · exact r31_28
  · exact r31_29
  · exact r31_30
  · exact r31_31
theorem allCutChecks (i j k : Fin 32) : checkCut i j k=true := by
  exact (List.all_eq_true.mp (allRows i j)) k (by simp)

theorem cut_checked (i j k : Fin 32) :
    cutLevel i j k=0 ∨ check (env i j k) (317/200) (gamma j) (1/5000)=true := by
  simpa [checkCut] using allCutChecks i j k

/-- Every selected cut excludes its entire closed physical box. No cut
truth, nonzero determinant or unequal-L premise is supplied. -/
theorem every_selected_cut_sound (i j k : Fin 32) (hs : cutLevel i j k≠0)
    (r : Fin 11 → ℝ) (h : ∀ a,(env i j k a).Mem (r a))
    (ha : 0≤r 4) (hy : r 6≤(gamma j:ℝ)*r 5)
    (hf : r 5+(1/5000:ℝ)≤r 6 → ConsecutiveRunCancellation.margin2A (data r)<0) : False := by
  exact check_sound ((cut_checked i j k).resolve_left hs) h ha hy (by simpa using hf)

#print axioms allCutChecks
#print axioms every_selected_cut_sound
end CollatzConjecture.FastEndpointFinite


end
-- END Collatz.Community.Ledger.FastEndpointAllCuts

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.ActualCap169Pair
section

/-! Fixed prime-free pair bounds on actual complete Collatz runs.
Original physical/Point/determinant/interval authors retain their credit.
The finite certificate and its interpretation are proved, not hypotheses.
GPT-6.1-Sol. -/
namespace CollatzConjecture.ActualCap169Pair
open ConsecutiveRunInterval ActualConsecutiveRunPoint ActualFastEndpoint FastEndpointFinite
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem gamma_pos (i : Fin 32) : (0:ℚ)<gamma i := by
  have h : ∀ i : Fin 32,(0:ℚ)<gamma i := by decide +kernel
  exact h i

theorem gamma_eq_growth (i : Fin 32) : (gamma i:ℝ)=growth ((bin i).lo:ℝ) := by
  fin_cases i <;> norm_num [gamma,bin,percent,growth]

theorem bin_growth (p : Point) (dom : Domain p 20000 169)
    (hg0 : p.h1≤growth p.a0) (hg1 : p.h2≤p.h1*growth p.a1)
    (i j : Fin 32) (hi : (bin i).Mem p.a0) (hj : (bin j).Mem p.a1) :
    p.h1≤(gamma i:ℝ) ∧ p.h2≤(gamma j:ℝ)*p.h1 ∧
      p.h2≤(gamma i:ℝ)*(gamma j:ℝ) := by
  have hw0 : growth p.a0≤(gamma i:ℝ) :=
    (growth_antitone hi.1).trans_eq (gamma_eq_growth i).symm
  have hw1 : growth p.a1≤(gamma j:ℝ) :=
    (growth_antitone hj.1).trans_eq (gamma_eq_growth j).symm
  have hp1 : p.h1≤(gamma i:ℝ) := hg0.trans hw0
  have hp2 : p.h2≤p.h1*(gamma j:ℝ) :=
    hg1.trans (mul_le_mul_of_nonneg_left hw1 dom.h1.1)
  have gp : (0:ℝ)≤gamma j := by exact_mod_cast (gamma_pos j).le
  refine ⟨hp1,by simpa only [mul_comm] using hp2,?_⟩
  exact hp2.trans (mul_le_mul_of_nonneg_right hp1 gp)

theorem env_mem (p : Point) (dom : Domain p 20000 169)
    (hg0 : p.h1≤growth p.a0) (hg1 : p.h2≤p.h1*growth p.a1)
    (i j k : Fin 32) (hi : (bin i).Mem p.a0) (hj : (bin j).Mem p.a1)
    (hk : (bin k).Mem p.a2) (ht : (cutValue i j k:ℝ)≤p.h2) :
    ∀ a,(env i j k a).Mem (realEnv p a) := by
  have hg := bin_growth p dom hg0 hg1 i j hi hj
  have gp : (0:ℝ)<gamma j := by exact_mod_cast gamma_pos j
  have hx : (cutValue i j k:ℝ)/(gamma j:ℝ)≤p.h1 :=
    (div_le_iff₀ gp).mpr (by simpa only [mul_comm] using ht.trans hg.2.1)
  intro a
  fin_cases a
  · simpa [env,realEnv,I.Mem] using dom.theta
  · simpa [env,realEnv,I.Mem] using dom.t
  · simpa [env,realEnv] using hi
  · simpa [env,realEnv] using hj
  · simpa [env,realEnv] using hk
  · dsimp only [env,realEnv,I.Mem]
    push_cast
    exact ⟨hx,hg.1⟩
  · dsimp only [env,realEnv,I.Mem]
    push_cast
    exact ⟨ht,hg.2.2⟩
  · simpa [env,realEnv,I.Mem] using dom.v0
  · simpa [env,realEnv,I.Mem] using dom.v1
  · simpa [env,realEnv,I.Mem] using dom.e0
  · simpa [env,realEnv,I.Mem] using dom.e1

theorem point_pair_bound (p : Point) (dom : Domain p 20000 169)
    (hg0 : p.h1≤growth p.a0) (hg1 : p.h2≤p.h1*growth p.a1)
    (i j k : Fin 32) (hi : (bin i).Mem p.a0) (hj : (bin j).Mem p.a1)
    (hk : (bin k).Mem p.a2)
    (hf : p.h1+1/5000≤p.h2 →
      ConsecutiveRunCancellation.margin2A (data (realEnv p))<0) :
    p.h2≤(pairBound i j k:ℝ) := by
  have hg := bin_growth p dom hg0 hg1 i j hi hj
  have hcut : p.h2≤(cutValue i j k:ℝ) := by
    by_cases hs : cutLevel i j k=0
    · have he : cutValue i j k=10 := by simp [cutValue,hs,level]
      rw [he]
      norm_num
      nlinarith [dom.h2.2]
    · by_contra! hn
      have hm := env_mem p dom hg0 hg1 i j k hi hj hk hn.le
      exact every_selected_cut_sound i j k hs (realEnv p) hm dom.a2.1 hg.2.1 hf
  simpa only [pairBound,Rat.cast_min,Rat.cast_mul] using le_min hg.2.2 hcut

/- The actual state is selected from the cofactor alone, so shared
endpoints have exactly the same state in neighboring pair bounds. -/
theorem exists_bin (a : ℝ) (ha : 0≤a ∧ a≤1) : ∃ i : Fin 32,(bin i).Mem a := by
  by_cases h0 : a≤(2:ℝ)/100
  · refine ⟨0,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h1 : a≤(4:ℝ)/100
  · refine ⟨1,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h2 : a≤(6:ℝ)/100
  · refine ⟨2,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h3 : a≤(8:ℝ)/100
  · refine ⟨3,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h4 : a≤(10:ℝ)/100
  · refine ⟨4,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h5 : a≤(12:ℝ)/100
  · refine ⟨5,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h6 : a≤(14:ℝ)/100
  · refine ⟨6,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h7 : a≤(16:ℝ)/100
  · refine ⟨7,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h8 : a≤(18:ℝ)/100
  · refine ⟨8,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h9 : a≤(20:ℝ)/100
  · refine ⟨9,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h10 : a≤(22:ℝ)/100
  · refine ⟨10,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h11 : a≤(24:ℝ)/100
  · refine ⟨11,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h12 : a≤(26:ℝ)/100
  · refine ⟨12,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h13 : a≤(28:ℝ)/100
  · refine ⟨13,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h14 : a≤(30:ℝ)/100
  · refine ⟨14,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h15 : a≤(32:ℝ)/100
  · refine ⟨15,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h16 : a≤(34:ℝ)/100
  · refine ⟨16,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h17 : a≤(36:ℝ)/100
  · refine ⟨17,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h18 : a≤(38:ℝ)/100
  · refine ⟨18,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h19 : a≤(40:ℝ)/100
  · refine ⟨19,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h20 : a≤(42:ℝ)/100
  · refine ⟨20,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h21 : a≤(44:ℝ)/100
  · refine ⟨21,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h22 : a≤(48:ℝ)/100
  · refine ⟨22,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h23 : a≤(52:ℝ)/100
  · refine ⟨23,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h24 : a≤(58:ℝ)/100
  · refine ⟨24,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h25 : a≤(60:ℝ)/100
  · refine ⟨25,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h26 : a≤(62:ℝ)/100
  · refine ⟨26,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h27 : a≤(64:ℝ)/100
  · refine ⟨27,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h28 : a≤(66:ℝ)/100
  · refine ⟨28,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h29 : a≤(76:ℝ)/100
  · refine ⟨29,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  by_cases h30 : a≤(88:ℝ)/100
  · refine ⟨30,?_⟩
    norm_num [bin,percent,I.Mem]
    constructor <;> linarith [ha.1,ha.2]
  refine ⟨31,?_⟩
  norm_num [bin,percent,I.Mem]
  constructor <;> linarith [ha.1,ha.2]

def chooseBin (a : ℝ) (ha : 0≤a ∧ a≤1) : Fin 32 := Classical.choose (exists_bin a ha)
theorem chooseBin_spec (a : ℝ) (ha : 0≤a ∧ a≤1) : (bin (chooseBin a ha)).Mem a :=
  Classical.choose_spec (exists_bin a ha)

open HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough CompleteRunNormalization
variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

def state (s : Fin (heavy w).card) (i : ℕ) : Fin 32 :=
  chooseBin (alpha w s i) (alpha_bounds w ha hd hi s i)

theorem state_spec (s : Fin (heavy w).card) (i : ℕ) :
    (bin (state w ha hd hi s i)).Mem (alpha w s i) :=
  chooseBin_spec _ _

/-- No prime, Growth, finite-certificate, or supplied coordinate premise. -/
theorem actual_pair_bound (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k) (hc : (heavy w).card≤169)
    (hb : 20000≤height w s b) (hj : 20000≤height w s j) (hk : 20000≤height w s k) :
    height w s k≤(pairBound (state w ha hd hi s b)
      (state w ha hd hi s j) (state w ha hd hi s k):ℝ)*height w s b := by
  have dom := actual_domain w ha hd hi s he0 he1 20000 (by norm_num) hb hj hk 169 hc
  have hg := actual_pair_growth w ha hd hi s he0 he1
  have hb0 := state_spec w ha hd hi s b
  have hb1 := state_spec w ha hd hi s j
  have hb2 := state_spec w ha hd hi s k
  have hf := actual_fast_margin w ha hd hi s he0 he1 hb hj hk
  have hp := point_pair_bound (actualPoint w s b j k) dom hg.1 hg.2
    (state w ha hd hi s b) (state w ha hd hi s j) (state w ha hd hi s k) hb0 hb1 hb2 hf
  exact (div_le_iff₀ (height_pos w ha hd hi s b)).mp hp

#print axioms point_pair_bound
#print axioms actual_pair_bound
end
end CollatzConjecture.ActualCap169Pair

end
-- END Collatz.Community.Ledger.ActualCap169Pair

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Cap169DataBridge
section

/-! Exact data identity between the independently checked cut and weight
encodings of the SAME immutable cap169 resource. All original proof/data
credits are preserved. This does not rerun or replace the weight theorem. -/
namespace CollatzConjecture.Cap169DataBridge
open FastEndpointFinite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def packedArray : Array ℕ := #[1847886891283953703510720651657861041152315403291398797456167523441969238277987957476908895389986871531254450401083140954600904851128218864624703185195207746471365184436409513839134906345053138744481045220967374640300572073677806314561538567788451653953378797625323735821137987447617142221748260031510691521080324383379920453242650623946052501251808983573055082292738145041247179953970825449448829541459156877015201307482310240201204790870824391175197029403621648034276742295246459887788579931368569437696222771937590222312271078873048818518360182600571891119286204258385859495216947311591705880522168562571983992275139014593461028724177007410601029073446467397969334021122037270825457755086471704689567965317551393427192798697786030040226375544860324674984817789889852299331315698913475537565784837902861999121511831131152743651673469483805320768251249590023403960232905761347808688593289879323023693975340889422929104979723020327492983537770481039351501902343654760550874570466410391239793523116347982689137667796385647920920552524301787152398431775290374238932218049442811298074986430382455424033,1847886891116677437568763778541448149145725942588021233169974671612318861942332662117044868826038137022211361302278142531960545667528538519434207450287279577107380793676399491751727204862637241921253402164604620521314105722909309081407398679315679289901001570504942144267997956032800912600464710466563341082601736073015352178968206506332435532356419042903544088585416850375383480011555146653137025326060284889593806951925172557536574433061301171735339078468938127244405131013922287892496811377203439637483443545780853618546583714863925361375702575019743410543871132588943064923293702552177706521719471654021685811901734374340934797822800448657538765984313805824034631006460493959553646219638950937037200225215009799596708746425847355128313013125123036974476015874085476153724047222669049061173171893488550200491347516693178255268083500826675109136045158617493101378847934692684064850697499659023462896493622770951984058578602900284857214623402583983974983477119371716168348779623628741363417465574458483387037556938530054649550870796068787658977782526752380764895001848589160911490447764506371195937,51596088898458865630517209282406240952798133493020399762005645577450877606471048042639615313806604273820853550304233362588530317350340785011875043025733614954174968552879400366645870517095869326201409809457362902295887788535842242525750466568772720196730158305726259042333893937259307687585915922359377996170948934848805892839966541753921973830715390901781937010060495239536194151181320439231131397163297409841982839036934043205713227561576212788411846473800052761143713156762333184644402270309247886395263129426189156654389751325714271216555448611666151150899725083454929399896527700308302850973426296391723219398229060896019658143565170492225813228469425476242290747522145574361449491024535729173195111264196529484507422633759514942921300373325784443325610841769308110608730834754267830216032036388742368348091152908391289526442571836301090399415827882855852074047829716125587879319125219996070098604081730403319630207799771656084316945917028459872272471717673254308457812120068399382718482486772605663832017347441370205760728537702559314177927520720954642448257180334381852407482561367976739873,51596088898458865630517209282406240952798132234573639902811226758617528287152312688440015607095395852929694055881959506167151888629848771366304553378215514338234421808436541232258982144004880622708840141765509054616038170301659334897720389057831551269455912971369942712087488473513504214954904592198721459924489718698510764983964485257260076283251666375704355324696922479514114079435811760805046938133013543582706080079571315857749742200783849912794391553113935306615106738162400673495769228483565417252176629408092894008548929657208154347490708704398994877508825230016862534476115210664337100585459199282468146563759704362737588333322631541351795124045073745512255028159834494407920621843850870803880759763900638998161570794538736937980923649861109557793199111793119852252788303299452442449451131868808368810318064113783582107462180744789762232578147634461412224950395728334985974098842865504282171699794647027931960623174793081051167520365300589723614311110976183485945340671255600547245865352455030962308459424006672504869688255179064585313161731198423761435056431779189985665517921641996256289,1662481448286005321223345373473223475281869051264730218766249322187189979876119354984943684341931449049809015796723860233947991764772034211336145393581454532068546557275737767367339477879972520725324676811190636240219500602383337943599264889793455065612342272759064410325500551964460556320865220204682061919535265301035730228447296194017058362065499544435714060862758296586314075139927067161888541926690657660924984255553956982525964092599737367706753638451200764144505800849616282410775722743522817868408980136043266349051955885305085491080879070084862867124387867291454320352043568336224707719719711958163240390376299713709208194632430093826904571967686339431283269556248276223971336518563050968755542926318737851985633081244813658812588939579337378047348213804559441256598256001469450603229538382810402685455525992775847295667425887252176462016502915175452558776324885405871961031476933502631545487732325608066536769429017070492434985849387531978416113924103956220177388359912200349843898118566770906083417640469815626088731810098873366309128101756034725444911627344702949750446654911157732672545,1662481448118729055281388500356810583275279590435385083795725745736497135773868947806955497734907039858554606585477163691323559160218906248449689133859511629709009571265546874863655053081976079002551799895782286122183379580277622466421563516491124465519784891314092757102663592212220744124408908028883449066603227425710999164034761090632163779329501469118863516292220249495194383323329705872501496722386376658826677670677576773904476166200739551942021072208831723321118017893802075983832901262345035826322920249929997149615121903853319294386112925964803144542990027684245919864619797682847281359321562442406656494762352947827523286525489636561932054168707418387803203718013369244704156428800190907658232059745872437904480386654481149857547132881918000216627159883010271027075751692322757531954320929702639350538642679603488032682725248603917464674857846351097470245934505285935023245364186574455986420861649830221738779627688280294430496567554076014554471613488034625037330520671395162920592969833478755498865681268217204675276483602116812072663874790664858602384118501919892699339867387327021089825,45802168810163717723181826382926966859402790570037049492645950699033919822114465856252639728303675253970378632388713463937266450148120506668370544056673695798690449374995562882754199642090061746164657284386400591301083445039299966239850500193681390310834666722980037699408716224603053832182746731589278092585716025161872340263784920857274087806984434719746261073144852839795390904379611679445843984443417228054961767738469974250748541447974063650335751191915102839348890355595128137158184224235769356009450677569318347895924032377002363731924964965977910713252724934140634173602549524895525666387598065536760352723645518025944510922744640598164634171372823744205040851097424944484211619233261488972849908959734799297845036068187232276369574663569646163882446295266717768634145633464370337086547607898393820619265514183541608085426371936281163631495756352255878604379083338954129915071571129319351875773484407296486824852603888342710015934246328547492575923959468193015833144043668100683257494480160253034902932050631167747193997253205190658172250530665191552223211702033398144465754955007264850977,1482694352045570526278011770385090078074163497784201308959544631202085938292086954098213253936306434171321922866847347867625659046796410738684964246060537281278606871613280287765839914978056927915205971221613685059787067773538558867059645194764258009419032550560215430052753713603723113797130006567419891150551241366476787121881059000323109507836203006418161599590771048080743648337026317337197797625279522778827564442194155669712716897864470292371298397580522935645362312864680766271209421256716235470421235370674268331009826440914774691873310513974147567127376087732358740905478115945187784241416756890516213067334600837358908488380267492724323421440445901294214099815638930764416802819145962847848421032333883598268533818021173718950445492499197032467503176590641207355060756564629965356990316591575073172983134191351115483799956877772786465173775438666240496505134687215031062151320317303326097492705410609612509347290560975085943170114255341945767003146406667950491165137654237613914764181694904509557126271647639532027175835989985613456569017234718932163573756997895915080071393792247580361761,1477076005293284322246656247573473812286628620931003156031123162608752139841841661800828912494308496643235091399613415764099114667435086564808101452306187322555521341963488266587230434157705802564886582606016953206983040394061240630523919711290003427649122715699590018133393264681393911934144154575539488100458930863411270541789294813158433996753860868753418192719986527784042995823859076923233146056827573242239893259054701565399121504380806472256694570683047512855752537773231841437602830062345995961732855553963315872620890801017980051543393668042365065180877301600354459752729039897020518946129147608162502373235930352621621576619690419349797693127671143747758523940805742389342788144742879656718451203325038536696062761882201389203818907475104805761576091690760386047144487928205840964323446471070797578450906812390058536822415271922038741255336900992522427993320901797288701069571275460176067692039422105115798672548641828801469359832383427864137218797526407289077905665067795048956293309689732064366129721047722376134900489470460280175882527106841489494812011210038530496908002944607891522593,1477076005293284322246656247573473812286628620926947494712433952496660562228154562070420968447378814961691150099282924823821917122405060058004930429305178906584782334263487562347353274545298865891269396050443751709139207766443493798005255769166170553439296640133290080306066480938883073272710060284967915025525229543618668217687856758932753500271818915087233768096914366893239548282963875637489397117037122257693872604055132466105223356836898837788966781449526058600150557243080073180246209220643104716733471663969375029681860733589965576073204966990609691638801308032870016667733201573531019228769839437516049766754925362399282839905346380147565069078286066262102063747491326546182970582192946549784936021554190441322451839310069971038605858128761542123774859300832356388052431765173630581094324179540753366190074864079257069208020155404293736837785880389476453850404266474799455039216198819356458569107932090583271659516423289144351061616306071226822075527216602407967159023581632769821375665331931581699656293880189625798971042979116557719534535244655224450985758632035833847176685495828637320225,40008248889144835757803316599860584772596908598187848606491997892968068141901053137945590080065351721934044503018352272688478667137282548239741372801566899919145953839518404445267725671708410853591162778568215385506069114694608128339810478250634941689011593261902072690662928243616739998686681650757194146260320955246175349482695912362022191018964972312367284482781092053317558912641496102932327014537177323002854837080303639783534014301336877349449754438045905782907517607919869198732530638426332048563457485946927640031066500944903687855343925122799719921222347609659037104207148858418679944524574223656013607723831834855519095176987172992099489800164890233091823949811312413351637920649749302985670617454091484327508184861191420966656168518422237190862813765631508173999434383375165357684017185017153627761086661135688324676251595346234995786381096931546392361670241955350840419116720013096070874927121350420544680267231211199346288525035183883888656709341971267485355007685076677164269410864687347279454111194461843328395312396778955163435421293463990407710366589716703275405726962157517571105,1297288909220125793243279517601753307085512528401608395603961651593148362702724343885560850114758625085453774124841288402340068568500307764815576437088264898808503455075112646038781521254569082090453360024092541212262330513855602048450562224033294196733902267025064940044433915079180035519611327787545906447457267685619790199916497715972091098583942765362077209921000776296144313051224020256088332049595422862514430343426753191773795401610399391765598480153779600089140843126005586497341319915648301464800948434128846639478338570236778709001110824631761444406949986428920986917501331795566533261805731133706576175940197579447023819759315041965284983758634661563133796205782183662504177223546637150942896720068626947940871520923112663368034850785207710460650843544858417987996704975362052675156806547631240068825655300232195874388729297599493306799039948849497569747999809050317001210556884431266983382277342736431537183858556397778088051349969363542042495177960395490896056791412077010310132196071770269046010339272573482554405396257624878952481984625577778407233293011525997508325855126890960946209,1291670567820680099354543934515349585508840433166654047686352912681429988792991681484893992222255157224608409118604937485283313895461048290086607364301843873663844153374771810052548386070261042887577590374047125864295533964350714181318002146666742605486966499888818439609918478470440816376884504906908139915441197055869460952662293784815037981512707608973447285280752225067549987794365709248324783681480045214362982279561148658730324578378727550706626944545973719253676796198552063137097613171892213579206268548400201686649572891123558697126513354504656083154279202065728658584200498146351400316541975389816682151605619212691430937877293794470626980878382427430179535313090040190825030132289418252920321921036928707480030623682349987051588838114843519815858070830148975959068838940541111962936305158896320190561943874477486986406436951072702193080264593910128340108628541116023452592589353011424224575968534663329885472407123226312051164948577450529097612223599027111766805390710425712004306591990137409853312073062764824857253068844070020579129191030613171790668790230200320806567089765733861721121,34389907489699141869067733513456863195924813362496005777429366010024329591624264570166508016489161358789521250899973486817746306829128490634135518938252973499849640620271463546157749479772216709796642001644797134217131757324887244971308741643662822728100428739323506273604669153970709058956648273472108993741200603497567334966535718796015193420220621168278692117235715560782733403715340051504672622260249009911808276987596222791628696492934957210484541296015742643844689322046802833830492301424233371382463950602661680532413175717615303196540761088845210725762904325881329596547122804036513462874808316671897583485507528992411910847516716176222480173132713084225733131088116267450041752305284101873745565407625617616383595072995820197654141332487705273698002764767303729401348739419870640084907457048450690722245276649544406757297354085092629850164307851210761593033639444941226681210390545140943939131016445877736676731768285342733375361542085633024752566957889836906674968721957368171818133278925773547948351016998573257483958986304297359386947351541211308189247984044809285870115193560719459361,23286749433615855568705142548445235249432404824661703684948158596599524579952422308648214209834372831067845052074170020684598414251180232889550623840320371371335541358906588520838590198418359594911700284492692937573011966970141878525350780544554334806524040006747588087017449892357901017612386322454247117244958530746582533412907325405496586602971308935094403608199273124915770317102725628866130116318083245801747357367595601779686374552895388973535049842894688590523410976172461910559574402201967291964742077014093024604439116971497326145092466295844698446838308546782332861987865338478346123566160926649250675895663195764674153325900854991905090346503170851431883752055298982940696219892708218086104769938552207373870874445348517226654045992584725227543866297238369906382370406048684866297725483237970341591721404177787179420642490389710998598882478741886840291997282919404442955432527674036298345956973149680219210968906865315734539619090433851668130430138798977448117671601020749351419836500306063153337242004313124463074878962407813821576021025,57999547372103763385313998897417570827058582977078244887898121156212937545493933365983542693580520997422857597632437330666271321480205029425600635585533105691457782791975966938886035590501684680044322949136151763905768843819869894405447289760066537970393621360232674507408100097098280781036938898591253582177503350516543623128811053116246708218512860571519728121785095555674479284625230998119268619532867087273831643776202621073450619847871965607990872898727774072734135817252061895461506990475922753292497091244970190550357846103462459821318736807448152320565825973796920355618826580424709656883077434159229511512959632270728002199061354504831980069105179462171002936545322386667216352038029046655133955921789379581279873421655263519069392021791198068286414764088463777021198532681827863501626930743026120541445120971277836419367835523771276095043372191244100960011285101715497021743130519494645358280079607933017706989818709118697817482322991154209,79763438419980789020521898144966866836504660402357416074570773150769271192891046583778670815653958373937867258055962801815031280993454365828469009632866529976984408918273751409683824793459753765225838080909046594397793773788778006381967819137637238549342608549942604857507873200360510426781763441681327783499665971996780004238485849714951677685719152103488897976516220187759321071706355833013095076041304512642560162846257054923058728838450288796697804362380504399959190523249997755307200329861516764329048123697385485540262153859226802704573908968680320201657878356547213421551621231314291550312565888639099429174365329637848898094448933319926461145543916436147765996134139820703611162558785518120219172017157678662032862591754250014375353607222394362962214771388572253042046406836962688079336964124206072222847457815704921234924346259621589973386429473,86603191052244833342600629173722615995220324991108681005187734163251068063829982750476271374636048592369181146762031751675681512663176872969374464458380355388796011019322601811066921983908360531573638080480445533915851601367277763299957868140973976685464408629348235773553858060798225557708247070758402249583765005920915749441185288362979794675266255244191035401346052700449673744461951118283021025720484184386632733832280840660058583409705016948962442038548424074990009711544085180910039950504619507622388237329623178598131333452518348807273608827724812396922536845372259491315697352321340371036634290272577181413353552762444428224400230307715793086824524615023106017004638930251536403215278055985597210032312991666465175509836666675760769460528948240745505,906678690356493024954496066764709668471320376536049089740905616202480195023129630915572443832688040052330654178591184883268149757660445958083682510431074858824588351877032149773184718616731886813877030774390420773817928052954344809325056992107687308557705639913371255253972813472661042705294281695899609857881215491460511260231859493249134982194844418336974374566133609721968678891538593504744213022158059179842697894660407454670832316192353950897755676441348136253670951482766938299925357678636585056227889814223192836111387011215612007583692049142159357054225907718877734508025454392774563571232610634743488564094735942876497405432179001258741279209030714401,680167562327249925911981331337022638744901443621931434305685773168881562028888343727628317298942363721067478494988118659916841043125530647830924916419418695572914857695958151387015599582632514338979946973385046897865612278822412170497576527623245172617130707868219319065147960349603365386166170723900576473588029879014773614380900429329022259557434582188305543847125012861892858507671006202036595672307316802536768151204263311920842921927609321967102698282349736359199109827510553950401812411755326912826973685532548249580374876037701175692121424264670417855218721,6287338841630399330417501588060437484003342610966632566539215011522094354430800992897146777530332031897790900003237646156374381119514354482525435014672586374364685165224407808307539950575770252851037544548972326895972441036131774184459683262071688122103296207605095607069099887148576576385454341389026529034970725518077377030803833816198181374513789385413189545166079165490258191615927859062242347555021842317765365764636365224727513333619809459778766104386367161377,4714035651966537569004547147359855354547904451558524567416309078458404359158684445526723797906493465193179050743252464195476556871983714988154280514827139591605720278886970281605113660440511852656342687544734362504786943451772996289019046418707922276018127345828169435796397598622790188430029444214132505673121266446743841347993308719009634246909404608915526358200779809,777737595079866814577933144510416425219800750197828490711615474950269169989437916091820152433906841299816555778408899274638369,0,0,0,0,0,0,0,0,0]

def rawCodeN (i j k : ℕ) : ℕ :=
  ((packedArray[i]?).getD 0 /2^(5*(j*32+k)))%32
def codesChecked : Bool := (List.range 32).all fun i => (List.range 32).all fun j =>
  (List.range 32).all fun k => decide (rawCodeN i j k=Cap169PairWeights.cutCodeN i j k)

theorem codes_checked : codesChecked=true := by decide +kernel
theorem packed_eq : ∀ i : Fin 32,packed i=(packedArray[i.val]?).getD 0 := by decide +kernel

theorem codes_equal (i j k : Fin 32) :
    cutLevel i j k=(Cap169PairWeights.cutCode i j k).val := by
  have h0 := (List.all_eq_true.mp codes_checked) i.val (List.mem_range.mpr i.isLt)
  have h1 := (List.all_eq_true.mp h0) j.val (List.mem_range.mpr j.isLt)
  have h2 := (List.all_eq_true.mp h1) k.val (List.mem_range.mpr k.isLt)
  have he : rawCodeN i.val j.val k.val=Cap169PairWeights.cutCodeN i.val j.val k.val :=
    of_decide_eq_true h2
  unfold cutLevel
  rw [packed_eq i]
  exact he

theorem source_equal : ∀ i : Fin 32,
    gamma i=(Cap169PairWeights.sourceRow i:ℚ)/20000 := by decide +kernel

theorem levels_equal : ∀ c : Fin 16,level c.val=
    (((Cap169PairWeights.levelTable[c.val]?).getD 0:ℕ):ℚ)/400000000 := by decide +kernel

theorem cut_equal (i j k : Fin 32) : cutValue i j k=
    (((Cap169PairWeights.levelTable[Cap169PairWeights.cutCodeN i.val j.val k.val]?).getD 0:ℕ):ℚ)/400000000 := by
  unfold cutValue
  rw [codes_equal,levels_equal]
  rfl

theorem scaled_min (a b c : ℕ) :
    min ((a:ℚ)/20000*((b:ℚ)/20000)) ((c:ℚ)/400000000)=
      ((min (a*b) c:ℕ):ℚ)/400000000 := by
  rw [Nat.cast_min,Nat.cast_mul,←min_div_div_right (by norm_num : (0:ℚ)≤400000000)]
  congr 1
  ring

theorem rational_edge (i j k : Fin 32) : pairBound i j k=
    (Cap169PairWeights.edgeNumerator i j k:ℚ)/400000000 := by
  rw [pairBound,source_equal i,source_equal j,cut_equal i j k]
  exact scaled_min _ _ _

theorem real_edge (i j k : Fin 32) : (pairBound i j k:ℝ)=Cap169PairWeights.edge i j k := by
  rw [rational_edge]
  push_cast
  rfl

#print axioms codes_equal
#print axioms real_edge
end CollatzConjecture.Cap169DataBridge

end
-- END Collatz.Community.Ledger.Cap169DataBridge

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.ActualCap169Growth
section

/-!
Complete elementary prime-free Growth on actual integral Collatz cycles
in the countercase with at most169 heavy destinations. All physical,
Point, determinant, interval and energy/weight authors retain their credit.
No Padé, prime estimate, Growth or table premise is supplied.
GPT-6.1-Sol.
-/
namespace CollatzConjecture.ActualCap169Growth
open HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough CompleteRunNormalization
open ActualConsecutiveRunPoint ActualCap169Pair
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

theorem one_edge (s : Fin (heavy w).card) {b j : ℕ} (he : edge w s b j) :
    height w s j≤(317/200:ℝ)*height w s b := by
  have h := (edge_growth w ha hd hi s he).trans
    (growth_bounds (alpha_bounds w ha hd hi s b)).2
  exact (div_le_iff₀ (height_pos w ha hd hi s b)).mp h

theorem pair_edge (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k) (hc : (heavy w).card≤169)
    (hb : 20000≤height w s b) (hj : 20000≤height w s j) (hk : 20000≤height w s k) :
    height w s k≤Cap169PairWeights.edge (state w ha hd hi s b)
      (state w ha hd hi s j) (state w ha hd hi s k)*height w s b := by
  rw [←Cap169DataBridge.real_edge]
  exact actual_pair_bound w ha hd hi s he0 he1 hc hb hj hk

/-- The prefactor is paid ONCE on the entire high interval. Every local
pair bound, state, domain and determinant inequality has been derived. -/
theorem high_segment (hc : (heavy w).card≤169)
    (s : Fin (heavy w).card) (a : ℕ → ℕ)
    (ht : ActualLastLowTrough.TroughIndices w s a)
    (b r : ℕ) (hbr : b≤r)
    (hh : ∀ k,b≤k → k≤r → (20000:ℝ)≤height w s (a k)) :
    height w s (a r)≤(59581/50000:ℝ)*(73/50:ℝ)^(r-b)*height w s (a b) := by
  let H : ℕ → ℝ := fun n => height w s (a (b+n))
  let st : ℕ → Fin 32 := fun n => state w ha hd hi s (a (b+n))
  have hpos : ∀ n,0≤H n := fun n => (height_pos w ha hd hi s (a (b+n))).le
  have hone : ∀ n,H (n+1)≤(317/200:ℝ)*H n := by
    intro n
    have h := one_edge w ha hd hi s (edge_of_troughIndices w s ht (b+n))
    simpa only [H,Nat.add_assoc] using h
  have hp : ∀ k,k+2≤r-b → H (k+2)≤
      Cap169PairWeights.edge (st k) (st (k+1)) (st (k+2))*H k := by
    intro k hk
    have h := pair_edge w ha hd hi s
      (edge_of_troughIndices w s ht (b+k))
      (edge_of_troughIndices w s ht (b+k+1)) hc
      (hh (b+k) (by omega) (by omega))
      (hh (b+k+1) (by omega) (by omega))
      (hh (b+k+2) (by omega) (by omega))
    simpa only [H,st,Nat.add_assoc] using h
  have h := Cap169PairWeights.high_segment_growth H st hpos hone (r-b) hp
  simpa only [H,Nat.add_zero,Nat.add_sub_of_le hbr] using h

/-- Global true-trough envelope, allowing any number of low-height visits.
This is not silently substituted for the arbitrary-heavy-endpoint envelope. -/
theorem restarted_troughs (hc : (heavy w).card≤169)
    (s : Fin (heavy w).card) (a : ℕ → ℕ)
    (ht : ActualLastLowTrough.TroughIndices w s a) (n : ℕ) :
    height w s (a n)≤(13/10:ℝ)*(73/50:ℝ)^n*max (height w s (a 0)) 20000 := by
  let H : ℕ → ℝ := fun n => height w s (a n)
  let st : ℕ → Fin 32 := fun n => state w ha hd hi s (a n)
  apply Cap169PairWeights.restarted_trough_growth H st
    (fun n => (height_pos w ha hd hi s (a n)).le) _ _ n
  · intro k
    exact one_edge w ha hd hi s (edge_of_troughIndices w s ht k)
  · intro k h0 h1 h2
    exact pair_edge w ha hd hi s (edge_of_troughIndices w s ht k)
      (edge_of_troughIndices w s ht (k+1)) hc h0 h1 h2

#print axioms pair_edge
#print axioms high_segment
#print axioms restarted_troughs
end
end CollatzConjecture.ActualCap169Growth

end
-- END Collatz.Community.Ledger.ActualCap169Growth

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.RaisedFloorScalar
section

/-!
Transport true-trough high-interval growth to arbitrary endpoint intervals.
The Uniform169 last-low and PairPotentialGrowth terminal-inside ideas retain
their authors' credit. This version preserves the exact raised restart floor
and also handles an arbitrary starting point inside a descending block.
GPT-6.1-Sol. All high-growth hypotheses remain explicit in this generic
lemma; the actual cap169 client supplies them from its completed theorem.
-/
namespace CollatzConjecture.RaisedFloorScalar
open Finset
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section

theorem max_le_scaled (x F D mu : ℝ) (hx : 0 ≤ x) (hD : 1 ≤ D)
    (hmu : 1 ≤ mu) (d : ℕ) : max x F ≤ D*mu^d*max x F := by
  have hm : 1 ≤ D*mu^d := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hmu)
  have hmax : 0 ≤ max x F := hx.trans (le_max_left _ _)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hm hmax

/-- The extra endpoint position pays for a terminal inside-descent factor. -/
theorem high_endpoint (H : ℕ → ℝ) (a : ℕ → ℕ)
    (mu theta C D : ℝ) (ha : StrictMono a) (hH : ∀ n,0 ≤ H n)
    (hmu : 1 ≤ mu) (htheta : 0 ≤ theta) (hD : 1 ≤ D) (hCD : C ≤ D)
    (hreset : C*theta ≤ D*mu)
    (hbetween : ∀ r i,a r < i → i ≤ a (r+1) → H i ≤ theta*H (a r))
    (b r j : ℕ) (hbr : b ≤ r) (hrj : a r ≤ j) (hjn : j < a (r+1))
    (hg : H (a r) ≤ C*mu^(r-b)*H (a b)) :
    H j ≤ D*mu^(j-a b)*H (a b) := by
  have hmu0 : 0 ≤ mu := zero_le_one.trans hmu
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hgap : r-b+a b ≤ a r := by
    simpa only [Nat.sub_add_cancel hbr] using ha.add_le_nat (r-b) b
  rcases eq_or_lt_of_le hrj with heq|hlt
  · have hs : r-b ≤ j-a b := by omega
    calc
      H j=H (a r) := by rw [heq]
      _ ≤ C*mu^(r-b)*H (a b) := hg
      _ ≤ D*mu^(r-b)*H (a b) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCD (pow_nonneg hmu0 _)) (hH _)
      _ ≤ D*mu^(j-a b)*H (a b) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hmu hs) hD0) (hH _)
  · have hs : r-b+1 ≤ j-a b := by omega
    calc
      H j ≤ theta*H (a r) := hbetween r j hlt (le_of_lt hjn)
      _ ≤ theta*(C*mu^(r-b)*H (a b)) := mul_le_mul_of_nonneg_left hg htheta
      _=(C*theta)*mu^(r-b)*H (a b) := by ring
      _ ≤ (D*mu)*mu^(r-b)*H (a b) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hreset (pow_nonneg hmu0 _)) (hH _)
      _=D*mu^(r-b+1)*H (a b) := by rw [pow_succ];ring
      _ ≤ D*mu^(j-a b)*H (a b) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hmu hs) hD0) (hH _)

/-- Restart at the last low true trough. The prefactor is paid once. -/
theorem from_trough (H : ℕ → ℝ) (a : ℕ → ℕ)
    (mu theta C D Hstar F : ℝ) (ha : StrictMono a) (ha0 : a 0=0)
    (hH : ∀ n,0 ≤ H n) (hmu : 1 ≤ mu) (htheta : 0 ≤ theta) (hD : 1 ≤ D)
    (hCD : C ≤ D) (hreset : C*theta ≤ D*mu) (hstar : 0 ≤ Hstar)
    (hF : Hstar ≤ F) (hcross : theta*Hstar ≤ mu*F)
    (hbetween : ∀ r i,a r < i → i ≤ a (r+1) → H i ≤ theta*H (a r))
    (hgrowth : ∀ b r,b ≤ r →
      (∀ k,b ≤ k → k ≤ r → Hstar ≤ H (a k)) →
      H (a r) ≤ C*mu^(r-b)*H (a b))
    (b j : ℕ) (hbj : a b ≤ j) :
    H j ≤ D*mu^(j-a b)*max (H (a b)) F := by
  classical
  have hmu0 : 0 ≤ mu := zero_le_one.trans hmu
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hF0 : 0 ≤ F := hstar.trans hF
  obtain ⟨r,hrj,hjn⟩ := Uniform169.trough_cover ha ha0 j
  have hbr : b ≤ r := by
    by_contra hn
    have hle : a (r+1) ≤ a b := ha.monotone (by omega)
    omega
  have habr : a b ≤ a r := ha.monotone hbr
  by_cases hall : ∀ k,b ≤ k → k ≤ r → Hstar ≤ H (a k)
  · have he := high_endpoint H a mu theta C D ha hH hmu htheta hD hCD hreset
      hbetween b r j hbr hrj hjn (hgrowth b r hbr hall)
    exact he.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  · have hex : ∃ k,b ≤ k ∧ k ≤ r ∧ H (a k) < Hstar := by
      push Not at hall
      exact hall
    let lows := (range (r+1)).filter (fun k=>b ≤ k ∧ H (a k) < Hstar)
    have hne : lows.Nonempty := by
      obtain ⟨k,hkb,hkr,hklow⟩ := hex
      exact ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),hkb,hklow⟩⟩
    let l := lows.max' hne
    have hl := Finset.max'_mem lows hne
    have hlr : l ≤ r := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hl).1)
    have hbl : b ≤ l := (mem_filter.mp hl).2.1
    have hlow : H (a l) < Hstar := (mem_filter.mp hl).2.2
    by_cases hlr_eq : l=r
    · have hrlow : H (a r) < Hstar := by simpa only [hlr_eq] using hlow
      rcases eq_or_lt_of_le hrj with heq|hlt
      · have hjlow : H j ≤ F := by rw [←heq];exact hrlow.le.trans hF
        exact (hjlow.trans (le_max_right _ _)).trans
          (max_le_scaled (H (a b)) F D mu (hH _) hD hmu (j-a b))
      · have hsteps : 1 ≤ j-a b := by omega
        have hpow : mu ≤ mu^(j-a b) := by
          simpa only [pow_one] using pow_le_pow_right₀ hmu hsteps
        have hweight : mu ≤ D*mu^(j-a b) :=
          hpow.trans (by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right hD (pow_nonneg hmu0 (j-a b)))
        calc
          H j ≤ theta*H (a r) := hbetween r j hlt (le_of_lt hjn)
          _ ≤ theta*Hstar := mul_le_mul_of_nonneg_left hrlow.le htheta
          _ ≤ mu*F := hcross
          _ ≤ (D*mu^(j-a b))*F := mul_le_mul_of_nonneg_right hweight hF0
          _ ≤ D*mu^(j-a b)*max (H (a b)) F :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    · have hlr_lt : l < r := by omega
      have hnext : l+1 ≤ r := by omega
      have hhigh : ∀ k,l+1 ≤ k → k ≤ r → Hstar ≤ H (a k) := by
        intro k hlk hkr
        by_contra hn
        have hm : k∈lows := mem_filter.mpr
          ⟨mem_range.mpr (by omega),by omega,lt_of_not_ge hn⟩
        have hkl : k ≤ l := Finset.le_max' lows k hm
        omega
      have hcstart : H (a (l+1)) ≤ mu*F := by
        calc
          _ ≤ theta*H (a l) := hbetween l (a (l+1)) (ha (by omega)) le_rfl
          _ ≤ theta*Hstar := mul_le_mul_of_nonneg_left hlow.le htheta
          _ ≤ mu*F := hcross
      have hnextj : a (l+1) ≤ j := (ha.monotone hnext).trans hrj
      have he := high_endpoint H a mu theta C D ha hH hmu htheta hD hCD hreset
        hbetween (l+1) r j hnext hrj hjn (hgrowth (l+1) r hnext hhigh)
      have hbstep : a b < a (l+1) := ha (by omega)
      have hs : j-a (l+1)+1 ≤ j-a b := by omega
      calc
        H j ≤ D*mu^(j-a (l+1))*H (a (l+1)) := he
        _ ≤ D*mu^(j-a (l+1))*(mu*F) :=
          mul_le_mul_of_nonneg_left hcstart (by positivity)
        _=D*mu^(j-a (l+1)+1)*F := by rw [pow_succ];ring
        _ ≤ D*mu^(j-a b)*F :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hmu hs) hD0) hF0
        _ ≤ D*mu^(j-a b)*max (H (a b)) F :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- An arbitrary start inside a descent first reaches a trough without
increasing height. This makes the growth bound reusable at EVERY index. -/
theorem every_interval (H : ℕ → ℝ) (a : ℕ → ℕ)
    (mu theta C D Hstar F : ℝ) (ha : StrictMono a) (ha0 : a 0=0)
    (hH : ∀ n,0 ≤ H n) (hmu : 1 ≤ mu) (htheta : 0 ≤ theta) (hD : 1 ≤ D)
    (hCD : C ≤ D) (hreset : C*theta ≤ D*mu) (hstar : 0 ≤ Hstar)
    (hF : Hstar ≤ F) (hcross : theta*Hstar ≤ mu*F)
    (hbetween : ∀ r i,a r < i → i ≤ a (r+1) → H i ≤ theta*H (a r))
    (hdrop : ∀ r i j,a r < i → i ≤ j → j ≤ a (r+1) → H j ≤ H i)
    (hgrowth : ∀ b r,b ≤ r →
      (∀ k,b ≤ k → k ≤ r → Hstar ≤ H (a k)) →
      H (a r) ≤ C*mu^(r-b)*H (a b)) (i d : ℕ) :
    H (i+d) ≤ D*mu^d*max (H i) F := by
  have hmu0 : 0 ≤ mu := zero_le_one.trans hmu
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  obtain ⟨r,hri,hinext⟩ := Uniform169.trough_cover ha ha0 i
  rcases eq_or_lt_of_le hri with heq|hlt
  · have h := from_trough H a mu theta C D Hstar F ha ha0 hH hmu htheta hD
      hCD hreset hstar hF hcross hbetween hgrowth r (i+d) (by omega)
    simpa only [heq,Nat.add_sub_cancel_left] using h
  · by_cases hbefore : i+d ≤ a (r+1)
    · exact ((hdrop r i (i+d) hlt (by omega) hbefore).trans (le_max_left _ _)).trans
        (max_le_scaled (H i) F D mu (hH i) hD hmu d)
    · have hstart : H (a (r+1)) ≤ H i := hdrop r i (a (r+1)) hlt hinext.le le_rfl
      have h := from_trough H a mu theta C D Hstar F ha ha0 hH hmu htheta hD
        hCD hreset hstar hF hcross hbetween hgrowth (r+1) (i+d) (by omega)
      have hs : i+d-a (r+1) ≤ d := by omega
      have hmax : 0 ≤ max (H i) F := (hH i).trans (le_max_left _ _)
      calc
        _ ≤ D*mu^(i+d-a (r+1))*max (H (a (r+1))) F := h
        _ ≤ D*mu^(i+d-a (r+1))*max (H i) F :=
          mul_le_mul_of_nonneg_left (max_le_max hstart le_rfl) (by positivity)
        _ ≤ D*mu^d*max (H i) F :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hmu hs) hD0) hmax

#print axioms high_endpoint
#print axioms from_trough
#print axioms every_interval
end
end CollatzConjecture.RaisedFloorScalar

end
-- END Collatz.Community.Ledger.RaisedFloorScalar

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.ActualCap169Envelope
section

/-!
The cap169 elementary1.46 Growth theorem now supplies the consumer's
arbitrary-heavy-endpoint transport, with the exact raised restart floor.
The true-trough, pair-potential, last-low, actual-dynamics and cycle-word
authors retain all their earlier proofs and credits. GPT-6.1-Sol.
No prime, table, finite-verification, Growth or supplied-envelope premise.
-/
namespace CollatzConjecture.ActualCap169Envelope
open Finset HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
open ActualLastLowTrough
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section

def restartFloor : ℝ := 1585000/73

theorem restartFloor_exact :
    restartFloor = (317/200:ℝ)*20000/(73/50) := by norm_num [restartFloor]

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a ∈ w,0 < a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

omit [NeZero (heavy w).card] in
/-- Nontriviality alone supplies the weak endpoint floor needed for descent. -/
theorem endpoint_floor (hne : cycleRoot w ≠ 1) (i : Fin (heavy w).card) :
    2 ≤ endpoint w i := by
  have hpos : 0 < endpoint w i := BinaryAlphabet.phaseHeight_pos w hd _
  by_contra! hn
  have he : endpoint w i=1 := by omega
  exact endpoint_not_reachesOne w ha hd hi hne i ⟨0,by simpa using he⟩

theorem between_bound (hne : cycleRoot w ≠ 1)
    (s : Fin (heavy w).card) (a : ℕ → ℕ) (ht : TroughIndices w s a)
    (r j : ℕ) (hrj : a r < j) (hjn : j ≤ a (r+1)) :
    height w s j ≤ (317/200:ℝ)*height w s (a r) := by
  have h := interior_span_bound w ha hd hi s (endpoint_floor w ha hd hi hne) hrj
    (fun k hkr hkj => interior_rise w s k (ht.2.2.2 r k hkr (hkj.trans_le hjn)))
  have hdelta : delta ≤ (317/200:ℝ) := delta_crude.2.trans (by norm_num)
  exact h.trans (mul_le_mul_of_nonneg_right hdelta (actualClock_pos w hd _).le)

/-- Every intervening rise is one, so starting inside the descent pays
no extra peak factor before the next true trough. -/
theorem interior_nonincrease (hne : cycleRoot w ≠ 1)
    (s : Fin (heavy w).card) (a : ℕ → ℕ) (ht : TroughIndices w s a)
    (r i j : ℕ) (hri : a r < i) (hij : i ≤ j) (hjn : j ≤ a (r+1)) :
    height w s j ≤ height w s i := by
  have hmono : ∀ k,i ≤ k → k ≤ j → height w s k ≤ height w s i := by
    intro k hik
    induction k,hik using Nat.le_induction with
    | base => intro _;exact le_rfl
    | succ k hk ih =>
      intro hkj
      have hrise : rise w s k=1 :=
        interior_rise w s k (ht.2.2.2 r k (by omega) (by omega))
      exact (interior_height_drop w ha hd hi s k hrise
        (endpoint_floor w ha hd hi hne _)).trans (ih (by omega))
  exact hmono j hij le_rfl

/-- Exact arbitrary-start/arbitrary-end bound, including cyclic wrap,
single-rise interiors and any number of returns below height20000. -/
theorem transport_of_troughs (hne : cycleRoot w ≠ 1)
    (hc : (heavy w).card ≤ 169) (s : Fin (heavy w).card)
    (a : ℕ → ℕ) (ht : TroughIndices w s a) (i d : ℕ) :
    height w s (i+d) ≤ (13/10:ℝ)*(73/50:ℝ)^d*
      max (height w s i) restartFloor := by
  apply RaisedFloorScalar.every_interval (height w s) a
    (73/50) (317/200) (59581/50000) (13/10) 20000 restartFloor
    ht.1 ht.2.1 (fun n => (actualClock_pos w hd _).le)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [restartFloor])
    (by norm_num [restartFloor])
    (between_bound w ha hd hi hne s a ht)
    (interior_nonincrease w ha hd hi hne s a ht)
  intro b r hbr hh
  exact ActualCap169Growth.high_segment w ha hd hi hc s a ht b r hbr hh

/-- The least phase supplies the required chronological true-trough
enumeration internally; there is no supplied sequence or Growth premise. -/
theorem transport (hne : cycleRoot w ≠ 1) (hc : (heavy w).card ≤ 169)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s ≤ endpoint w k) (i d : ℕ) :
    height w s (i+d) ≤ (13/10:ℝ)*(73/50:ℝ)^d*
      max (height w s i) restartFloor := by
  obtain ⟨a,ht⟩ := least_has_troughIndices w ha hd hi hne s hs
  exact transport_of_troughs w ha hd hi hne hc s a ht i d

theorem exists_root_transport (hne : cycleRoot w ≠ 1) (hc : (heavy w).card ≤ 169) :
    ∃ s : Fin (heavy w).card,
      (∀ k,endpoint w s ≤ endpoint w k) ∧
      ∀ i d,height w s (i+d) ≤ (13/10:ℝ)*(73/50:ℝ)^d*
        max (height w s i) restartFloor := by
  classical
  obtain ⟨s,_,hs⟩ := Finset.exists_min_image Finset.univ (endpoint w) Finset.univ_nonempty
  have hs' : ∀ k,endpoint w s ≤ endpoint w k := fun k => hs k (by simp)
  exact ⟨s,hs',transport w ha hd hi hne hc s hs'⟩

/-- Any externally certified height profile now bounds the actual period;
the remaining row/profile proof is explicitly separate. -/
theorem period_le_profile (s : Fin (heavy w).card) (Y : ℕ → ℝ)
    (hY : ∀ j,j < (heavy w).card → height w s j ≤ Y j) :
    (w.length:ℝ) ≤ ∑ j ∈ range (heavy w).card,Y j := by
  rw [← total_rises w s]
  apply sum_le_sum
  intro j hj
  exact (length_le_clock w ha hd hi _).trans (hY j (mem_range.mp hj))

#print axioms transport_of_troughs
#print axioms transport
#print axioms exists_root_transport
#print axioms period_le_profile
end
end CollatzConjecture.ActualCap169Envelope

end
-- END Collatz.Community.Ledger.ActualCap169Envelope

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Native113WindowGeneric
section


/-!
Exact-theta window clients for the newly kernel-proved natural-rise rows.
The modular row, actual-dynamics and exact-height authors retain credit.
The finite verified-convergence premise occurs only in the height-window
conversion, where it supplies the phase floors. GPT-6.1-Sol.
-/
namespace CollatzConjecture.TwoRiseWindowInputs
open Finset HeavyCyclic ActualTrueTrough HercherThreeRise CompleteRunNormalization Fin.CommRing
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

theorem exact_window_of_unwrapped_sum
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (hne : cycleRoot w≠1) (s : Fin (heavy w).card) (j r T : ℕ)
    (hrise : (∑ i∈range r,rise w s (j+i))≤T) :
    height w s (j+r)≤height w s j+(theta-1)*(T:ℝ)-(r:ℝ)+
      (ExactHeightWindow.consumerError r:ℝ)/(2:ℝ)^71 := by
  have hs : (∑ i∈range r,episodeLength w (phase w s j+(i:Fin (heavy w).card)))≤T := by
    simpa only [rise,phase,Nat.cast_add,add_assoc] using hrise
  have h := ExactHeightWindow.required_window_from_natural_bound w ha hd hi
    verified hne (phase w s j) r T hs
  simpa only [height,phase,Nat.cast_add,add_assoc] using h

#print axioms exact_window_of_unwrapped_sum
end
end CollatzConjecture.TwoRiseWindowInputs

end
-- END Collatz.Community.Ledger.Native113WindowGeneric
