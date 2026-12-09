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
def liftPart0a (W m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => lo c W
  | f+1, b, c => cond (Nat.ble W b) (lo c W)
      (let d:=min W (Nat.add b b)
       let j:=Nat.sub d b
       let v:=lo (Nat.mul (lo m d) c) d
       let q:=Nat.shiftRight (Nat.sub v 1) b
       let z:=lo (Nat.mul (lo c j) q) j
       let upper:=lo (Nat.sub (p2 j) z) j
       liftPart0a W m f d (Nat.add c (Nat.shiftLeft upper b)))
def seedPart0a (W a : Nat) : Nat := liftPart0a W (powLo W 64 3 a 1) 64 1 1

theorem c0 : anchorCheck 303796123 303925532 48 80 8 27969538 8700001 289876123 1 (seedPart0a 27969538 289876123)=true := by decide +kernel

theorem r0 : RangeCond 298576123 312625532 289876123 298576124 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=289876123) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=27969538) c0 (by decide) (by decide) (by decide) (by decide)



theorem c1 : anchorCheck 303796123 303925532 48 80 8 45369540 8700001 281176122 1 (seedPart0a 45369540 281176122)=true := by decide +kernel

theorem r1 : RangeCond 298576123 312625532 281176122 289876123 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=281176122) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=45369540) c1 (by decide) (by decide) (by decide) (by decide)



theorem c2 : anchorCheck 303796123 303925532 48 80 8 62769542 8700001 272476121 1 (seedPart0a 62769542 272476121)=true := by decide +kernel

theorem r2 : RangeCond 298576123 312625532 272476121 281176122 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=272476121) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=62769542) c2 (by decide) (by decide) (by decide) (by decide)



theorem c3 : anchorCheck 303796123 303925532 48 80 8 80169544 8700001 263776120 1 (seedPart0a 80169544 263776120)=true := by decide +kernel

theorem r3 : RangeCond 298576123 312625532 263776120 272476121 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=263776120) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=80169544) c3 (by decide) (by decide) (by decide) (by decide)



theorem c4 : anchorCheck 303796123 303925532 48 80 8 97569546 8700001 255076119 1 (seedPart0a 97569546 255076119)=true := by decide +kernel

theorem r4 : RangeCond 298576123 312625532 255076119 263776120 := by

  exact checked_range (N:=298576123) (B:=312625532) (top:=255076119) (h:=8700000) (σ:=5220000) (cnt:=1) (W:=97569546) c4 (by decide) (by decide) (by decide) (by decide)




end CollatzConjecture.S3Lite298576123
#print axioms CollatzConjecture.S3Lite298576123.r4
