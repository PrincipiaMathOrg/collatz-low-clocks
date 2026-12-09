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
def liftPart1a (W m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => lo c W
  | f+1, b, c => cond (Nat.ble W b) (lo c W)
      (let d:=min W (Nat.add b b)
       let j:=Nat.sub d b
       let v:=lo (Nat.mul (lo m d) c) d
       let q:=Nat.shiftRight (Nat.sub v 1) b
       let z:=lo (Nat.mul (lo c j) q) j
       let upper:=lo (Nat.sub (p2 j) z) j
       liftPart1a W m f d (Nat.add c (Nat.shiftLeft upper b)))
def seedPart1a (W a : Nat) : Nat := liftPart1a W (powLo W 64 3 a 1) 64 1 1

theorem c9 : anchorCheck 303796123 303925532 48 80 8 184569556 8700001 211576114 1 (seedPart1a 184569556 211576114)=true := by decide +kernel

theorem r9 : RangeCond 298576123 312625532 211576114 220276115 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=211576114) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=184569556) c9 (by decide) (by decide) (by decide) (by decide)



theorem c10 : anchorCheck 303796123 303925532 48 80 8 201969558 8700001 202876113 1 (seedPart1a 201969558 202876113)=true := by decide +kernel

theorem r10 : RangeCond 298576123 312625532 202876113 211576114 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=202876113) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=201969558) c10 (by decide) (by decide) (by decide) (by decide)



theorem c11 : anchorCheck 303796123 303925532 48 80 8 219369560 8700001 194176112 1 (seedPart1a 219369560 194176112)=true := by decide +kernel

theorem r11 : RangeCond 298576123 312625532 194176112 202876113 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=194176112) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=219369560) c11 (by decide) (by decide) (by decide) (by decide)



theorem c12 : anchorCheck 303796123 303925532 48 80 8 236769562 8700001 185476111 1 (seedPart1a 236769562 185476111)=true := by decide +kernel

theorem r12 : RangeCond 298576123 312625532 185476111 194176112 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=185476111) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=236769562) c12 (by decide) (by decide) (by decide) (by decide)



theorem c13 : anchorCheck 303796123 303925532 48 80 8 254169564 8700001 176776110 1 (seedPart1a 254169564 176776110)=true := by decide +kernel

theorem r13 : RangeCond 298576123 312625532 176776110 185476111 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=176776110) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=254169564) c13 (by decide) (by decide) (by decide) (by decide)




end CollatzConjecture.S3Lite298576123
#print axioms CollatzConjecture.S3Lite298576123.r13
