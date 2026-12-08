import Collatz.Community.Ledger.S3AnchorCertificate

set_option maxHeartbeats 0

set_option maxRecDepth 100000

set_option Elab.async false

namespace CollatzConjecture.S3Hensel185774861

open Collatz.TwoRise CollatzConjecture.S3AnchorKernel S3AnchorAssembly S3AnchorBlocks S3AnchorEvaluator

/- Full finite row certificate. All cofactors and positive falls are unrestricted.

Alick/Marshall checker and C4 / Run / weighted-budget author credits retained.

This is not the universal S3 theorem or unconditional170. -/

/- Candidate generation by upper-half Hensel correction.
The accepted anchorCheck independently verifies the final inverse. -/
def liftPart0 (W m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => lo c W
  | f+1, b, c => cond (Nat.ble W b) (lo c W)
      (let d:=min W (Nat.add b b)
       let j:=Nat.sub d b
       let v:=lo (Nat.mul (lo m d) c) d
       let q:=Nat.shiftRight (Nat.sub v 1) b
       let z:=lo (Nat.mul (lo c j) q) j
       let upper:=lo (Nat.sub (p2 j) z) j
       liftPart0 W m f d (Nat.add c (Nat.shiftLeft upper b)))
def seedPart0 (W a : Nat) : Nat := liftPart0 W (powLo W 64 3 a 1) 64 1 1

theorem c0 : anchorCheck 187694861 187839410 48 80 8 10384678 3200001 182574861 1 (seedPart0 10384678 182574861)=true := by decide +kernel

theorem r0 : RangeCond 185774861 191039410 182574861 185774862 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=182574861) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=10384678) c0 (by decide) (by decide) (by decide) (by decide)

theorem c1 : anchorCheck 187694861 187839410 48 80 8 16784680 3200001 179374860 1 (seedPart0 16784680 179374860)=true := by decide +kernel

theorem r1 : RangeCond 185774861 191039410 179374860 182574861 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=179374860) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=16784680) c1 (by decide) (by decide) (by decide) (by decide)

theorem c2 : anchorCheck 187694861 187839410 48 80 8 23184682 3200001 176174859 1 (seedPart0 23184682 176174859)=true := by decide +kernel

theorem r2 : RangeCond 185774861 191039410 176174859 179374860 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=176174859) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=23184682) c2 (by decide) (by decide) (by decide) (by decide)

theorem c3 : anchorCheck 187694861 187839410 48 80 8 29584684 3200001 172974858 1 (seedPart0 29584684 172974858)=true := by decide +kernel

theorem r3 : RangeCond 185774861 191039410 172974858 176174859 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=172974858) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=29584684) c3 (by decide) (by decide) (by decide) (by decide)

theorem c4 : anchorCheck 187694861 187839410 48 80 8 35984686 3200001 169774857 1 (seedPart0 35984686 169774857)=true := by decide +kernel

theorem r4 : RangeCond 185774861 191039410 169774857 172974858 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=169774857) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=35984686) c4 (by decide) (by decide) (by decide) (by decide)

theorem c5 : anchorCheck 187694861 187839410 48 80 8 42384688 3200001 166574856 1 (seedPart0 42384688 166574856)=true := by decide +kernel

theorem r5 : RangeCond 185774861 191039410 166574856 169774857 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=166574856) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=42384688) c5 (by decide) (by decide) (by decide) (by decide)

theorem c6 : anchorCheck 187694861 187839410 48 80 8 48784690 3200001 163374855 1 (seedPart0 48784690 163374855)=true := by decide +kernel

theorem r6 : RangeCond 185774861 191039410 163374855 166574856 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=163374855) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=48784690) c6 (by decide) (by decide) (by decide) (by decide)

theorem c7 : anchorCheck 187694861 187839410 48 80 8 55184692 3200001 160174854 1 (seedPart0 55184692 160174854)=true := by decide +kernel

theorem r7 : RangeCond 185774861 191039410 160174854 163374855 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=160174854) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=55184692) c7 (by decide) (by decide) (by decide) (by decide)

theorem c8 : anchorCheck 187694861 187839410 48 80 8 61584694 3200001 156974853 1 (seedPart0 61584694 156974853)=true := by decide +kernel

theorem r8 : RangeCond 185774861 191039410 156974853 160174854 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=156974853) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=61584694) c8 (by decide) (by decide) (by decide) (by decide)

theorem c9 : anchorCheck 187694861 187839410 48 80 8 67984696 3200001 153774852 1 (seedPart0 67984696 153774852)=true := by decide +kernel

theorem r9 : RangeCond 185774861 191039410 153774852 156974853 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=153774852) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=67984696) c9 (by decide) (by decide) (by decide) (by decide)

theorem c10 : anchorCheck 187694861 187839410 48 80 8 74384698 3200001 150574851 1 (seedPart0 74384698 150574851)=true := by decide +kernel

theorem r10 : RangeCond 185774861 191039410 150574851 153774852 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=150574851) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=74384698) c10 (by decide) (by decide) (by decide) (by decide)

theorem c11 : anchorCheck 187694861 187839410 48 80 8 80784700 3200001 147374850 1 (seedPart0 80784700 147374850)=true := by decide +kernel

theorem r11 : RangeCond 185774861 191039410 147374850 150574851 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=147374850) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=80784700) c11 (by decide) (by decide) (by decide) (by decide)

theorem c12 : anchorCheck 187694861 187839410 48 80 8 87184702 3200001 144174849 1 (seedPart0 87184702 144174849)=true := by decide +kernel

theorem r12 : RangeCond 185774861 191039410 144174849 147374850 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=144174849) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=87184702) c12 (by decide) (by decide) (by decide) (by decide)

theorem c13 : anchorCheck 187694861 187839410 48 80 8 93584704 3200001 140974848 1 (seedPart0 93584704 140974848)=true := by decide +kernel

theorem r13 : RangeCond 185774861 191039410 140974848 144174849 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=140974848) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=93584704) c13 (by decide) (by decide) (by decide) (by decide)

theorem c14 : anchorCheck 187694861 187839410 48 80 8 99984706 3200001 137774847 1 (seedPart0 99984706 137774847)=true := by decide +kernel

theorem r14 : RangeCond 185774861 191039410 137774847 140974848 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=137774847) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=99984706) c14 (by decide) (by decide) (by decide) (by decide)

theorem c15 : anchorCheck 187694861 187839410 48 80 8 106384708 3200001 134574846 1 (seedPart0 106384708 134574846)=true := by decide +kernel

theorem r15 : RangeCond 185774861 191039410 134574846 137774847 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=134574846) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=106384708) c15 (by decide) (by decide) (by decide) (by decide)

theorem c16 : anchorCheck 187694861 187839410 48 80 8 112784710 3200001 131374845 1 (seedPart0 112784710 131374845)=true := by decide +kernel

theorem r16 : RangeCond 185774861 191039410 131374845 134574846 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=131374845) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=112784710) c16 (by decide) (by decide) (by decide) (by decide)

theorem c17 : anchorCheck 187694861 187839410 48 80 8 119184712 3200001 128174844 1 (seedPart0 119184712 128174844)=true := by decide +kernel

theorem r17 : RangeCond 185774861 191039410 128174844 131374845 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=128174844) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=119184712) c17 (by decide) (by decide) (by decide) (by decide)

theorem c18 : anchorCheck 187694861 187839410 48 80 8 125584714 3200001 124974843 1 (seedPart0 125584714 124974843)=true := by decide +kernel

theorem r18 : RangeCond 185774861 191039410 124974843 128174844 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=124974843) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=125584714) c18 (by decide) (by decide) (by decide) (by decide)

theorem c19 : anchorCheck 187694861 187839410 48 80 8 131984716 3200001 121774842 1 (seedPart0 131984716 121774842)=true := by decide +kernel

theorem r19 : RangeCond 185774861 191039410 121774842 124974843 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=121774842) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=131984716) c19 (by decide) (by decide) (by decide) (by decide)

theorem c20 : anchorCheck 187694861 187839410 48 80 8 138384718 3200001 118574841 1 (seedPart0 138384718 118574841)=true := by decide +kernel

theorem r20 : RangeCond 185774861 191039410 118574841 121774842 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=118574841) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=138384718) c20 (by decide) (by decide) (by decide) (by decide)

theorem c21 : anchorCheck 187694861 187839410 48 80 8 144784720 3200001 115374840 1 (seedPart0 144784720 115374840)=true := by decide +kernel

theorem r21 : RangeCond 185774861 191039410 115374840 118574841 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=115374840) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=144784720) c21 (by decide) (by decide) (by decide) (by decide)

theorem c22 : anchorCheck 187694861 187839410 48 80 8 151184722 3200001 112174839 1 (seedPart0 151184722 112174839)=true := by decide +kernel

theorem r22 : RangeCond 185774861 191039410 112174839 115374840 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=112174839) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=151184722) c22 (by decide) (by decide) (by decide) (by decide)

theorem c23 : anchorCheck 187694861 187839410 48 80 8 157584724 3200001 108974838 1 (seedPart0 157584724 108974838)=true := by decide +kernel

theorem r23 : RangeCond 185774861 191039410 108974838 112174839 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=108974838) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=157584724) c23 (by decide) (by decide) (by decide) (by decide)

theorem c24 : anchorCheck 187694861 187839410 48 80 8 163984726 3200001 105774837 1 (seedPart0 163984726 105774837)=true := by decide +kernel

theorem r24 : RangeCond 185774861 191039410 105774837 108974838 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=105774837) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=163984726) c24 (by decide) (by decide) (by decide) (by decide)

theorem c25 : anchorCheck 187694861 187839410 48 80 8 170384728 3200001 102574836 1 (seedPart0 170384728 102574836)=true := by decide +kernel

theorem r25 : RangeCond 185774861 191039410 102574836 105774837 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=102574836) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=170384728) c25 (by decide) (by decide) (by decide) (by decide)

theorem c26 : anchorCheck 187694861 187839410 48 80 8 176784730 3200001 99374835 1 (seedPart0 176784730 99374835)=true := by decide +kernel

theorem r26 : RangeCond 185774861 191039410 99374835 102574836 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=99374835) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=176784730) c26 (by decide) (by decide) (by decide) (by decide)

theorem c27 : anchorCheck 187694861 187839410 48 80 8 183184732 3200001 96174834 1 (seedPart0 183184732 96174834)=true := by decide +kernel

theorem r27 : RangeCond 185774861 191039410 96174834 99374835 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=96174834) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=183184732) c27 (by decide) (by decide) (by decide) (by decide)

theorem c28 : anchorCheck 187694861 187839410 48 80 8 189584734 3200001 92974833 1 (seedPart0 189584734 92974833)=true := by decide +kernel

theorem r28 : RangeCond 185774861 191039410 92974833 96174834 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=92974833) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=189584734) c28 (by decide) (by decide) (by decide) (by decide)

end CollatzConjecture.S3Hensel185774861
#print axioms CollatzConjecture.S3Hensel185774861.r28
