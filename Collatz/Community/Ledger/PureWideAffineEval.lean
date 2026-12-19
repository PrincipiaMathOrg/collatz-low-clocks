import Collatz.Community.Ledger.PureConsecutiveUpper1344
import Collatz.Community.Ledger.PureConsecutiveReturn

namespace CollatzConjecture.PureWideAffineEval
open Function PurePackedSteps PureUpperAffineEval MixedLateSquare

set_option exponentiation.threshold 400000
set_option maxRecDepth 200000
set_option maxHeartbeats 24000000

/-- Use a bounded binary residue even when the full clock is longer than
the binary length of the input. -/
def chunks (width q x : ℕ) : ℕ := (fast width)^[q] x

theorem chunks_eq (width q x : ℕ) :
    chunks width q x = shortcutStep^[8*width*q] x := by
  unfold chunks
  induction q generalizing x with
  | zero => rfl
  | succ q ih =>
    have block : fast width x = shortcutStep^[8*width] x :=
      (fast_eq width x).trans (steps_eq width x)
    calc
      _ = (fast width)^[q] (fast width x) := by rw [iterate_succ_apply]
      _ = shortcutStep^[8*width*q] (fast width x) := ih _
      _ = shortcutStep^[8*width*q] (shortcutStep^[8*width] x) :=
        congrArg (shortcutStep^[8*width*q]) block
      _ = _ := by rw [Nat.mul_succ (8*width) q,iterate_add_apply]

def wide (n x : ℕ) : ℕ := fast (n%16) (chunks 16 (n/16) x)

theorem wide_eq (n x : ℕ) : wide n x = steps n x := by
  calc
    wide n x = steps (n%16) (chunks 16 (n/16) x) := fast_eq _ _
    _ = shortcutStep^[8*(n%16)] (chunks 16 (n/16) x) := steps_eq _ _
    _ = shortcutStep^[8*(n%16)] (shortcutStep^[128*(n/16)] x) :=
      congrArg (shortcutStep^[8*(n%16)]) (chunks_eq 16 (n/16) x)
    _ = shortcutStep^[8*n] x := by
      rw [←iterate_add_apply,show 8*(n%16)+128*(n/16)=8*n by omega]
    _ = steps n x := (steps_eq _ _).symm

def test (t p m n : ℕ) : Bool :=
  let a := exponent t
  let g := grade t
  let u := 3^(7*g+6)-17
  let x := wide m (3^(11*g+5)-1)
  let y := fast n u
  let v := fast p u
  decide (9*(8*p)≤a ∧ 8*m≤4*a ∧ 8*n≤a ∧ 0<v ∧
    196609*v<81000*source t ∧ 0<x ∧ 0<y ∧
    2^500*x<source t ∧ 2^500*y<source t)

theorem certify (t p m n : ℕ) (h : test t p m n=true) :
    PureConsecutiveReturn.strongShort t ∧ PureExitCertificates.Certified t := by
  apply PureConsecutiveReturn.certify t p m n
  unfold test at h
  unfold PureConsecutiveReturn.test
  simpa only [wide_eq, fast_eq] using h

theorem grade240 : PureConsecutiveReturn.strongShort 240 ∧ PureExitCertificates.Certified 240 :=
  certify 240 77 6352 403 (by decide +kernel)

theorem grade4096 : PureConsecutiveReturn.strongShort 4096 ∧ PureExitCertificates.Certified 4096 :=
  certify 4096 1372 95785 1699 (by decide +kernel)

#print axioms grade240
#print axioms grade4096
#print axioms wide_eq
#print axioms certify
end CollatzConjecture.PureWideAffineEval
