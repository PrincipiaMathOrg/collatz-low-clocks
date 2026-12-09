import Collatz.Community.Ledger.S3LiteCore

set_option maxHeartbeats 0

set_option maxRecDepth 100000

set_option Elab.async false

namespace CollatzConjecture.S3Lite298576123

open Collatz.TwoRise CollatzConjecture.RiseLite.Kernel RiseLite.Assembly RiseLite.Blocks RiseLite.Eval

/- Full finite row certificate. All cofactors and positive falls are unrestricted.

Alick/Marshall checker and C4 / Run / weighted-budget author credits retained.

This is not the universal S3 theorem or unconditional170. -/

/- Candidate generation by upper-half Hensel correction.
The accepted anchorCheck independently verifies the final inverse. -/
def liftPart3 (W m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => lo c W
  | f+1, b, c => cond (Nat.ble W b) (lo c W)
      (let d:=min W (Nat.add b b)
       let j:=Nat.sub d b
       let v:=lo (Nat.mul (lo m d) c) d
       let q:=Nat.shiftRight (Nat.sub v 1) b
       let z:=lo (Nat.mul (lo c j) q) j
       let upper:=lo (Nat.sub (p2 j) z) j
       liftPart3 W m f d (Nat.add c (Nat.shiftLeft upper b)))
def seedPart3 (W a : Nat) : Nat := liftPart3 W (powLo W 64 3 a 1) 64 1 1

theorem c27 : anchorCheck 303796123 303925532 48 80 8 497769592 8700001 54976096 1 (seedPart3 497769592 54976096)=true := by decide +kernel

theorem r27 : RangeCond 298576123 312625532 54976096 63676097 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=54976096) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=497769592) c27 (by decide) (by decide) (by decide) (by decide)



theorem c28 : anchorCheck 303796123 303925532 48 80 8 515169594 8700001 46276095 1 (seedPart3 515169594 46276095)=true := by decide +kernel

theorem r28 : RangeCond 298576123 312625532 46276095 54976096 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=46276095) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=515169594) c28 (by decide) (by decide) (by decide) (by decide)



theorem c29 : anchorCheck 303796123 303925532 48 80 8 532569596 8700001 37576094 1 (seedPart3 532569596 37576094)=true := by decide +kernel

theorem r29 : RangeCond 298576123 312625532 37576094 46276095 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=37576094) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=532569596) c29 (by decide) (by decide) (by decide) (by decide)



theorem c30 : anchorCheck 303796123 303925532 48 80 8 549969598 8700001 28876093 1 (seedPart3 549969598 28876093)=true := by decide +kernel

theorem r30 : RangeCond 298576123 312625532 28876093 37576094 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=28876093) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=549969598) c30 (by decide) (by decide) (by decide) (by decide)



theorem c31 : anchorCheck 303796123 303925532 48 80 8 567369600 8700001 20176092 1 (seedPart3 567369600 20176092)=true := by decide +kernel

theorem r31 : RangeCond 298576123 312625532 20176092 28876093 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=20176092) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=567369600) c31 (by decide) (by decide) (by decide) (by decide)



theorem c32 : anchorCheck 303796123 303925532 48 80 8 584769602 8700001 11476091 1 (seedPart3 584769602 11476091)=true := by decide +kernel

theorem r32 : RangeCond 298576123 312625532 11476091 20176092 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=11476091) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=584769602) c32 (by decide) (by decide) (by decide) (by decide)



theorem c33 : anchorCheck 303796123 303925532 48 80 8 602169604 8700001 2776090 1 (seedPart3 602169604 2776090)=true := by decide +kernel

theorem r33 : RangeCond 298576123 312625532 2776090 11476091 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=2776090) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=602169604) c33 (by decide) (by decide) (by decide) (by decide)


end CollatzConjecture.S3Lite298576123
#print axioms CollatzConjecture.S3Lite298576123.r33
