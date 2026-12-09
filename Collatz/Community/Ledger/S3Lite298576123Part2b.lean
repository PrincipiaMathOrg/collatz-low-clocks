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
def liftPart2b (W m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => lo c W
  | f+1, b, c => cond (Nat.ble W b) (lo c W)
      (let d:=min W (Nat.add b b)
       let j:=Nat.sub d b
       let v:=lo (Nat.mul (lo m d) c) d
       let q:=Nat.shiftRight (Nat.sub v 1) b
       let z:=lo (Nat.mul (lo c j) q) j
       let upper:=lo (Nat.sub (p2 j) z) j
       liftPart2b W m f d (Nat.add c (Nat.shiftLeft upper b)))
def seedPart2b (W a : Nat) : Nat := liftPart2b W (powLo W 64 3 a 1) 64 1 1

theorem c23 : anchorCheck 303796123 303925532 48 80 8 428169584 8700001 89776100 1 (seedPart2b 428169584 89776100)=true := by decide +kernel

theorem r23 : RangeCond 298576123 312625532 89776100 98476101 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=89776100) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=428169584) c23 (by decide) (by decide) (by decide) (by decide)



theorem c24 : anchorCheck 303796123 303925532 48 80 8 445569586 8700001 81076099 1 (seedPart2b 445569586 81076099)=true := by decide +kernel

theorem r24 : RangeCond 298576123 312625532 81076099 89776100 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=81076099) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=445569586) c24 (by decide) (by decide) (by decide) (by decide)



theorem c25 : anchorCheck 303796123 303925532 48 80 8 462969588 8700001 72376098 1 (seedPart2b 462969588 72376098)=true := by decide +kernel

theorem r25 : RangeCond 298576123 312625532 72376098 81076099 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=72376098) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=462969588) c25 (by decide) (by decide) (by decide) (by decide)



theorem c26 : anchorCheck 303796123 303925532 48 80 8 480369590 8700001 63676097 1 (seedPart2b 480369590 63676097)=true := by decide +kernel

theorem r26 : RangeCond 298576123 312625532 63676097 72376098 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=63676097) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=480369590) c26 (by decide) (by decide) (by decide) (by decide)


end CollatzConjecture.S3Lite298576123
#print axioms CollatzConjecture.S3Lite298576123.r26
