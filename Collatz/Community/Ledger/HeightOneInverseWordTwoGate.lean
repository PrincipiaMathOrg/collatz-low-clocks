import Collatz.Community.Ledger.HeightOneInverseWordAffine
import Collatz.Community.Ledger.HeightOneInverseWordGateSpread

namespace CollatzConjecture.HeightOneInverseWordTwoGate

open HeightOneInverseWordTail HeightOneInverseWordAffine HeightOneInverseWordGateSpread

/-- Recover a forward affine head directly from the volunteer's reverse-word identity. -/
theorem forward_head {w : List Bool} {head start : ℚ} (fit : reverseHead w head=start) :
    head=(3:ℚ)^odds w*start/2^w.length + weight w := by
  have hr := reverseHead_affine w head
  rw [fit] at hr
  have h2 : (2:ℚ)^w.length ≠ 0 := by positivity
  apply (sub_eq_iff_eq_add).1
  apply (eq_div_iff h2).2
  rw [mul_comm]
  exact hr.symm

/-- Any pair of genuine literal inverse words to D+1 and 9D, with the correct
respective affine slopes, has normalized registered difference at most one. -/
theorem two_gate (w u : List Bool) (D d X Y : ℚ) (p q : ℕ)
    (clock : u.length=w.length) (stride : (2:ℚ)^w.length ≤ d)
    (lower : reverseHead w X=D+1)
    (lowerSlope : (3:ℚ)^p=d*3^odds w/2^w.length)
    (upper : reverseHead u Y=9*D)
    (upperSlope : (3:ℚ)^q=9*d*3^odds u/2^u.length) :
    |Y/(3:ℚ)^q-X/(3:ℚ)^p| ≤ 1 :=
  original_gate_spread w u D d X Y p q clock stride (forward_head lower) lowerSlope
      (forward_head upper) upperSlope

#print axioms forward_head
#print axioms two_gate

end CollatzConjecture.HeightOneInverseWordTwoGate
