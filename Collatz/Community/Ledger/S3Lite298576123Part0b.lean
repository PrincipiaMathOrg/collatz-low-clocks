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
def liftPart0b (W m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => lo c W
  | f+1, b, c => cond (Nat.ble W b) (lo c W)
      (let d:=min W (Nat.add b b)
       let j:=Nat.sub d b
       let v:=lo (Nat.mul (lo m d) c) d
       let q:=Nat.shiftRight (Nat.sub v 1) b
       let z:=lo (Nat.mul (lo c j) q) j
       let upper:=lo (Nat.sub (p2 j) z) j
       liftPart0b W m f d (Nat.add c (Nat.shiftLeft upper b)))
def seedPart0b (W a : Nat) : Nat := liftPart0b W (powLo W 64 3 a 1) 64 1 1

theorem c5 : anchorCheck 303796123 303925532 48 80 8 114969548 8700001 246376118 1 (seedPart0b 114969548 246376118)=true := by decide +kernel

theorem r5 : RangeCond 298576123 312625532 246376118 255076119 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=246376118) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=114969548) c5 (by decide) (by decide) (by decide) (by decide)



theorem c6 : anchorCheck 303796123 303925532 48 80 8 132369550 8700001 237676117 1 (seedPart0b 132369550 237676117)=true := by decide +kernel

theorem r6 : RangeCond 298576123 312625532 237676117 246376118 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=237676117) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=132369550) c6 (by decide) (by decide) (by decide) (by decide)



theorem c7 : anchorCheck 303796123 303925532 48 80 8 149769552 8700001 228976116 1 (seedPart0b 149769552 228976116)=true := by decide +kernel

theorem r7 : RangeCond 298576123 312625532 228976116 237676117 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=228976116) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=149769552) c7 (by decide) (by decide) (by decide) (by decide)



theorem c8 : anchorCheck 303796123 303925532 48 80 8 167169554 8700001 220276115 1 (seedPart0b 167169554 220276115)=true := by decide +kernel

theorem r8 : RangeCond 298576123 312625532 220276115 228976116 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=220276115) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=167169554) c8 (by decide) (by decide) (by decide) (by decide)


end CollatzConjecture.S3Lite298576123
#print axioms CollatzConjecture.S3Lite298576123.r8
