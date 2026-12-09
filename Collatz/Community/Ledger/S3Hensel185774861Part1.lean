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
def liftPart1 (W m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => lo c W
  | f+1, b, c => cond (Nat.ble W b) (lo c W)
      (let d:=min W (Nat.add b b)
       let j:=Nat.sub d b
       let v:=lo (Nat.mul (lo m d) c) d
       let q:=Nat.shiftRight (Nat.sub v 1) b
       let z:=lo (Nat.mul (lo c j) q) j
       let upper:=lo (Nat.sub (p2 j) z) j
       liftPart1 W m f d (Nat.add c (Nat.shiftLeft upper b)))
def seedPart1 (W a : Nat) : Nat := liftPart1 W (powLo W 64 3 a 1) 64 1 1

theorem c29 : anchorCheck 187694861 187839410 48 80 8 195984736 3200001 89774832 1 (seedPart1 195984736 89774832)=true := by decide +kernel

theorem r29 : RangeCond 185774861 191039410 89774832 92974833 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=89774832) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=195984736) c29 (by decide) (by decide) (by decide) (by decide)

theorem c30 : anchorCheck 187694861 187839410 48 80 8 202384738 3200001 86574831 1 (seedPart1 202384738 86574831)=true := by decide +kernel

theorem r30 : RangeCond 185774861 191039410 86574831 89774832 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=86574831) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=202384738) c30 (by decide) (by decide) (by decide) (by decide)

theorem c31 : anchorCheck 187694861 187839410 48 80 8 208784740 3200001 83374830 1 (seedPart1 208784740 83374830)=true := by decide +kernel

theorem r31 : RangeCond 185774861 191039410 83374830 86574831 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=83374830) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=208784740) c31 (by decide) (by decide) (by decide) (by decide)

theorem c32 : anchorCheck 187694861 187839410 48 80 8 215184742 3200001 80174829 1 (seedPart1 215184742 80174829)=true := by decide +kernel

theorem r32 : RangeCond 185774861 191039410 80174829 83374830 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=80174829) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=215184742) c32 (by decide) (by decide) (by decide) (by decide)

theorem c33 : anchorCheck 187694861 187839410 48 80 8 221584744 3200001 76974828 1 (seedPart1 221584744 76974828)=true := by decide +kernel

theorem r33 : RangeCond 185774861 191039410 76974828 80174829 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=76974828) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=221584744) c33 (by decide) (by decide) (by decide) (by decide)

theorem c34 : anchorCheck 187694861 187839410 48 80 8 227984746 3200001 73774827 1 (seedPart1 227984746 73774827)=true := by decide +kernel

theorem r34 : RangeCond 185774861 191039410 73774827 76974828 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=73774827) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=227984746) c34 (by decide) (by decide) (by decide) (by decide)

theorem c35 : anchorCheck 187694861 187839410 48 80 8 234384748 3200001 70574826 1 (seedPart1 234384748 70574826)=true := by decide +kernel

theorem r35 : RangeCond 185774861 191039410 70574826 73774827 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=70574826) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=234384748) c35 (by decide) (by decide) (by decide) (by decide)

theorem c36 : anchorCheck 187694861 187839410 48 80 8 240784750 3200001 67374825 1 (seedPart1 240784750 67374825)=true := by decide +kernel

theorem r36 : RangeCond 185774861 191039410 67374825 70574826 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=67374825) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=240784750) c36 (by decide) (by decide) (by decide) (by decide)

theorem c37 : anchorCheck 187694861 187839410 48 80 8 247184752 3200001 64174824 1 (seedPart1 247184752 64174824)=true := by decide +kernel

theorem r37 : RangeCond 185774861 191039410 64174824 67374825 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=64174824) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=247184752) c37 (by decide) (by decide) (by decide) (by decide)

theorem c38 : anchorCheck 187694861 187839410 48 80 8 253584754 3200001 60974823 1 (seedPart1 253584754 60974823)=true := by decide +kernel

theorem r38 : RangeCond 185774861 191039410 60974823 64174824 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=60974823) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=253584754) c38 (by decide) (by decide) (by decide) (by decide)

theorem c39 : anchorCheck 187694861 187839410 48 80 8 259984756 3200001 57774822 1 (seedPart1 259984756 57774822)=true := by decide +kernel

theorem r39 : RangeCond 185774861 191039410 57774822 60974823 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=57774822) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=259984756) c39 (by decide) (by decide) (by decide) (by decide)

theorem c40 : anchorCheck 187694861 187839410 48 80 8 266384758 3200001 54574821 1 (seedPart1 266384758 54574821)=true := by decide +kernel

theorem r40 : RangeCond 185774861 191039410 54574821 57774822 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=54574821) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=266384758) c40 (by decide) (by decide) (by decide) (by decide)

theorem c41 : anchorCheck 187694861 187839410 48 80 8 272784760 3200001 51374820 1 (seedPart1 272784760 51374820)=true := by decide +kernel

theorem r41 : RangeCond 185774861 191039410 51374820 54574821 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=51374820) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=272784760) c41 (by decide) (by decide) (by decide) (by decide)

theorem c42 : anchorCheck 187694861 187839410 48 80 8 279184762 3200001 48174819 1 (seedPart1 279184762 48174819)=true := by decide +kernel

theorem r42 : RangeCond 185774861 191039410 48174819 51374820 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=48174819) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=279184762) c42 (by decide) (by decide) (by decide) (by decide)

theorem c43 : anchorCheck 187694861 187839410 48 80 8 285584764 3200001 44974818 1 (seedPart1 285584764 44974818)=true := by decide +kernel

theorem r43 : RangeCond 185774861 191039410 44974818 48174819 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=44974818) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=285584764) c43 (by decide) (by decide) (by decide) (by decide)

theorem c44 : anchorCheck 187694861 187839410 48 80 8 291984766 3200001 41774817 1 (seedPart1 291984766 41774817)=true := by decide +kernel

theorem r44 : RangeCond 185774861 191039410 41774817 44974818 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=41774817) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=291984766) c44 (by decide) (by decide) (by decide) (by decide)

theorem c45 : anchorCheck 187694861 187839410 48 80 8 298384768 3200001 38574816 1 (seedPart1 298384768 38574816)=true := by decide +kernel

theorem r45 : RangeCond 185774861 191039410 38574816 41774817 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=38574816) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=298384768) c45 (by decide) (by decide) (by decide) (by decide)

theorem c46 : anchorCheck 187694861 187839410 48 80 8 304784770 3200001 35374815 1 (seedPart1 304784770 35374815)=true := by decide +kernel

theorem r46 : RangeCond 185774861 191039410 35374815 38574816 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=35374815) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=304784770) c46 (by decide) (by decide) (by decide) (by decide)

theorem c47 : anchorCheck 187694861 187839410 48 80 8 311184772 3200001 32174814 1 (seedPart1 311184772 32174814)=true := by decide +kernel

theorem r47 : RangeCond 185774861 191039410 32174814 35374815 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=32174814) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=311184772) c47 (by decide) (by decide) (by decide) (by decide)

theorem c48 : anchorCheck 187694861 187839410 48 80 8 317584774 3200001 28974813 1 (seedPart1 317584774 28974813)=true := by decide +kernel

theorem r48 : RangeCond 185774861 191039410 28974813 32174814 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=28974813) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=317584774) c48 (by decide) (by decide) (by decide) (by decide)

theorem c49 : anchorCheck 187694861 187839410 48 80 8 323984776 3200001 25774812 1 (seedPart1 323984776 25774812)=true := by decide +kernel

theorem r49 : RangeCond 185774861 191039410 25774812 28974813 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=25774812) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=323984776) c49 (by decide) (by decide) (by decide) (by decide)

theorem c50 : anchorCheck 187694861 187839410 48 80 8 330384778 3200001 22574811 1 (seedPart1 330384778 22574811)=true := by decide +kernel

theorem r50 : RangeCond 185774861 191039410 22574811 25774812 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=22574811) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=330384778) c50 (by decide) (by decide) (by decide) (by decide)

theorem c51 : anchorCheck 187694861 187839410 48 80 8 336784780 3200001 19374810 1 (seedPart1 336784780 19374810)=true := by decide +kernel

theorem r51 : RangeCond 185774861 191039410 19374810 22574811 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=19374810) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=336784780) c51 (by decide) (by decide) (by decide) (by decide)

theorem c52 : anchorCheck 187694861 187839410 48 80 8 343184782 3200001 16174809 1 (seedPart1 343184782 16174809)=true := by decide +kernel

theorem r52 : RangeCond 185774861 191039410 16174809 19374810 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=16174809) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=343184782) c52 (by decide) (by decide) (by decide) (by decide)

theorem c53 : anchorCheck 187694861 187839410 48 80 8 349584784 3200001 12974808 1 (seedPart1 349584784 12974808)=true := by decide +kernel

theorem r53 : RangeCond 185774861 191039410 12974808 16174809 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=12974808) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=349584784) c53 (by decide) (by decide) (by decide) (by decide)

theorem c54 : anchorCheck 187694861 187839410 48 80 8 355984786 3200001 9774807 1 (seedPart1 355984786 9774807)=true := by decide +kernel

theorem r54 : RangeCond 185774861 191039410 9774807 12974808 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=9774807) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=355984786) c54 (by decide) (by decide) (by decide) (by decide)

theorem c55 : anchorCheck 187694861 187839410 48 80 8 362384788 3200001 6574806 1 (seedPart1 362384788 6574806)=true := by decide +kernel

theorem r55 : RangeCond 185774861 191039410 6574806 9774807 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=6574806) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=362384788) c55 (by decide) (by decide) (by decide) (by decide)

theorem c56 : anchorCheck 187694861 187839410 48 80 8 368784790 3200001 3374805 1 (seedPart1 368784790 3374805)=true := by decide +kernel

theorem r56 : RangeCond 185774861 191039410 3374805 6574806 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=3374805) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=368784790) c56 (by decide) (by decide) (by decide) (by decide)

theorem c57 : anchorCheck 187694861 187839410 48 80 8 375184792 3200001 174804 1 (seedPart1 375184792 174804)=true := by decide +kernel

theorem r57 : RangeCond 185774861 191039410 174804 3374805 := by

  exact checked_range (N:=185774861) (B:=191039410) (top:=174804) (h:=3200000) (σ:=1920000) (cnt:=1) (W:=375184792) c57 (by decide) (by decide) (by decide) (by decide)

end CollatzConjecture.S3Hensel185774861
#print axioms CollatzConjecture.S3Hensel185774861.r57
