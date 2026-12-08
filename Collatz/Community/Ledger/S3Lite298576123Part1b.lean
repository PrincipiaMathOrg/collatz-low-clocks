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
def liftPart1b (W m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => lo c W
  | f+1, b, c => cond (Nat.ble W b) (lo c W)
      (let d:=min W (Nat.add b b)
       let j:=Nat.sub d b
       let v:=lo (Nat.mul (lo m d) c) d
       let q:=Nat.shiftRight (Nat.sub v 1) b
       let z:=lo (Nat.mul (lo c j) q) j
       let upper:=lo (Nat.sub (p2 j) z) j
       liftPart1b W m f d (Nat.add c (Nat.shiftLeft upper b)))
def seedPart1b (W a : Nat) : Nat := liftPart1b W (powLo W 64 3 a 1) 64 1 1

theorem c14 : anchorCheck 303796123 303925532 48 80 8 271569566 8700001 168076109 1 (seedPart1b 271569566 168076109)=true := by decide +kernel

theorem r14 : RangeCond 298576123 312625532 168076109 176776110 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=168076109) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=271569566) c14 (by decide) (by decide) (by decide) (by decide)



theorem c15 : anchorCheck 303796123 303925532 48 80 8 288969568 8700001 159376108 1 (seedPart1b 288969568 159376108)=true := by decide +kernel

theorem r15 : RangeCond 298576123 312625532 159376108 168076109 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=159376108) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=288969568) c15 (by decide) (by decide) (by decide) (by decide)



theorem c16 : anchorCheck 303796123 303925532 48 80 8 306369570 8700001 150676107 1 (seedPart1b 306369570 150676107)=true := by decide +kernel

theorem r16 : RangeCond 298576123 312625532 150676107 159376108 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=150676107) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=306369570) c16 (by decide) (by decide) (by decide) (by decide)



theorem c17 : anchorCheck 303796123 303925532 48 80 8 323769572 8700001 141976106 1 (seedPart1b 323769572 141976106)=true := by decide +kernel

theorem r17 : RangeCond 298576123 312625532 141976106 150676107 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=141976106) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=323769572) c17 (by decide) (by decide) (by decide) (by decide)


end CollatzConjecture.S3Lite298576123
#print axioms CollatzConjecture.S3Lite298576123.r17
