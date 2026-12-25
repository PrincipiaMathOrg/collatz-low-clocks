import Mathlib.Tactic.LinearCombination
import Collatz.Community.Ledger.HeightOneInverseWordTwoGate

namespace CollatzConjecture.HeightOneInverseWordOriginalLine

open HeightOneInverseWordTail HeightOneInverseWordAffine HeightOneInverseWordTwoGate

/-- One physical rail, parametrized by its actual integral affine gate coordinate. -/
theorem centered (w : List Bool) (X A a d C k : ℚ) (p : ℕ)
    (fit : reverseHead w X = A+3^p*k)
    (slope : a*d*3^odds w*3^p=2^w.length*C) :
    a*d*(X-weight w)=C*(A/3^p+k) := by
  have two : (2:ℚ)^w.length ≠ 0 := by positivity
  have three : (3:ℚ)^p ≠ 0 := by positivity
  have coeff : a*d*3^odds w/2^w.length=C/3^p :=
    (div_eq_div_iff two three).2 (by linear_combination slope)
  calc
    _ = a*d*((3:ℚ)^odds w*(A+3^p*k)/2^w.length) := by
      rw [sub_eq_iff_eq_add.mpr (forward_head fit)]
    _ = (a*d*3^odds w/2^w.length)*(A+3^p*k) := by ring
    _ = C*(A/3^p+k) := by rw [coeff]; field_simp

/-- The exact signed difference before comparing the gap to the registered spread. -/
theorem line (w u : List Bool) (L U A B a b d C k : ℚ) (p q : ℕ)
    (raw : a*L-b*U=3708)
    (leftFit : reverseHead w L = A+3^p*k) (rightFit : reverseHead u U=B+3^q*k)
    (leftSlope : a*d*3^odds w*3^p=2^w.length*C)
    (rightSlope : b*d*3^odds u*3^q=2^u.length*C) :
    d*(3708-a*weight w+b*weight u)=C*(A/3^p-B/3^q) := by
  rw [←raw]
  linear_combination (centered w L A a d C k p leftFit leftSlope) -
    (centered u U B b d C k q rightFit rightSlope)

/-- Absolute slope control at the same original parameter, with explicit clock and positive slope. -/
theorem registered_bound (w u : List Bool) (L U A B a b d C k : ℚ) (p q : ℕ)
    (raw : a*L-b*U=3708) (nonneg : 0≤C)
    (stride : (2:ℚ)^w.length≤d)
    (leftFit : reverseHead w L=A+3^p*k) (rightFit : reverseHead u U=B+3^q*k)
    (leftSlope : a*d*3^odds w*3^p=2^w.length*C)
    (rightSlope : b*d*3^odds u*3^q=2^u.length*C) :
    (2:ℚ)^w.length * |3708-a*weight w+b*weight u| ≤ C*|A/3^p-B/3^q| := by
  have hd : 0≤d := le_trans (by positivity : (0:ℚ)≤2^w.length) stride
  have exactLine := congrArg abs (line w u L U A B a b d C k p q raw leftFit rightFit leftSlope rightSlope)
  rw [abs_mul, abs_of_nonneg hd, abs_mul, abs_of_nonneg nonneg] at exactLine
  exact (mul_le_mul_of_nonneg_right stride (abs_nonneg _)).trans_eq exactLine

theorem actual_heads (s : ℕ) :
    (3:ℚ)^7*(107049618+3^18*(s:ℚ))-(234117510858+3^25*(s:ℚ))=3708 := by ring

#print axioms registered_bound
#print axioms actual_heads

end CollatzConjecture.HeightOneInverseWordOriginalLine
