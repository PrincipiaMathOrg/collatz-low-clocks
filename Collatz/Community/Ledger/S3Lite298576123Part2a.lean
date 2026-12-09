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
def liftPart2a (W m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => lo c W
  | f+1, b, c => cond (Nat.ble W b) (lo c W)
      (let d:=min W (Nat.add b b)
       let j:=Nat.sub d b
       let v:=lo (Nat.mul (lo m d) c) d
       let q:=Nat.shiftRight (Nat.sub v 1) b
       let z:=lo (Nat.mul (lo c j) q) j
       let upper:=lo (Nat.sub (p2 j) z) j
       liftPart2a W m f d (Nat.add c (Nat.shiftLeft upper b)))
def seedPart2a (W a : Nat) : Nat := liftPart2a W (powLo W 64 3 a 1) 64 1 1

theorem c18 : anchorCheck 303796123 303925532 48 80 8 341169574 8700001 133276105 1 (seedPart2a 341169574 133276105)=true := by decide +kernel

theorem r18 : RangeCond 298576123 312625532 133276105 141976106 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=133276105) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=341169574) c18 (by decide) (by decide) (by decide) (by decide)



theorem c19 : anchorCheck 303796123 303925532 48 80 8 358569576 8700001 124576104 1 (seedPart2a 358569576 124576104)=true := by decide +kernel

theorem r19 : RangeCond 298576123 312625532 124576104 133276105 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=124576104) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=358569576) c19 (by decide) (by decide) (by decide) (by decide)



theorem c20 : anchorCheck 303796123 303925532 48 80 8 375969578 8700001 115876103 1 (seedPart2a 375969578 115876103)=true := by decide +kernel

theorem r20 : RangeCond 298576123 312625532 115876103 124576104 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=115876103) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=375969578) c20 (by decide) (by decide) (by decide) (by decide)



theorem c21 : anchorCheck 303796123 303925532 48 80 8 393369580 8700001 107176102 1 (seedPart2a 393369580 107176102)=true := by decide +kernel

theorem r21 : RangeCond 298576123 312625532 107176102 115876103 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=107176102) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=393369580) c21 (by decide) (by decide) (by decide) (by decide)



theorem c22 : anchorCheck 303796123 303925532 48 80 8 410769582 8700001 98476101 1 (seedPart2a 410769582 98476101)=true := by decide +kernel

theorem r22 : RangeCond 298576123 312625532 98476101 107176102 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=98476101) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=410769582) c22 (by decide) (by decide) (by decide) (by decide)




end CollatzConjecture.S3Lite298576123
#print axioms CollatzConjecture.S3Lite298576123.r22
