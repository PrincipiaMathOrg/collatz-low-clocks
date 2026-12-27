import Collatz.Community.Ledger.HeightOneInverseWordIntegerGap
import Collatz.Community.Ledger.HeightOneInverseWordEvenError
import Collatz.Community.Ledger.HeightOneInverseWordTwoGate

namespace CollatzConjecture.HeightOneInverseWordPhysicalGap

open HeightOneInverseWordEvenError HeightOneInverseWordTail HeightOneInverseWordAffine
open HeightOneInverseWordTwoGate HeightOneInverseWordIntegerGap

theorem flat_identity (p : List Bool) (head X : ℚ) (met : reverseHead p head=X+1) :
    2^p.length*(head-flat p)=3^odds p*X := by
  rw [forward_head met,flat]
  field_simp
  ring

theorem at_physical_prefix (p q : List Bool) (same:p.length=q.length)
    (X Y A B i k : ℕ) (a b : ℚ)
    (raw:a*((A:ℚ)+1)-b*((B:ℚ)+1)=3708) (sa:3*a=3^i) (sb:3*b=3^k)
    (xl:reverseHead p ((A:ℚ)+1)=(X:ℚ)+1) (yl:reverseHead q ((B:ℚ)+1)=(Y:ℚ)+1)
    (ux:X%3≠0) (uy:Y%3≠0) (distinct:A≠B)
    (physicalL:(shortcutStep^[p.length]) X=A) (physicalU:(shortcutStep^[q.length]) Y=B) :
    1 ≤ |3*2^p.length*(3708-a*flat p+b*flat q)| := by
  have xl':=flat_identity p _ _ xl
  have yl':=flat_identity q _ _ yl
  rw [←same] at yl' physicalU
  have n := nonzero_at_prefix p.length (i+odds p) (k+odds q) X Y A B distinct ux uy physicalL physicalU
  have scaled : 3*2^p.length*(3708-a*flat p+b*flat q) =
      ((3^(i+odds p)*X:ℕ):ℚ)-((3^(k+odds q)*Y:ℕ):ℚ) := by
    push_cast
    rw [pow_add,pow_add,←sa,←sb]
    linear_combination 3*a*xl' - 3*b*yl' - 3*2^p.length*raw
  rw [scaled]
  rcases lt_or_gt_of_ne n with lt|gt
  · have h:3^(i+odds p)*X+1≤3^(k+odds q)*Y := by omega
    have hc:((3^(i+odds p)*X:ℕ):ℚ)+1≤((3^(k+odds q)*Y:ℕ):ℚ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h:3^(k+odds q)*Y+1≤3^(i+odds p)*X := by omega
    have hc:((3^(k+odds q)*Y:ℕ):ℚ)+1≤((3^(i+odds p)*X:ℕ):ℚ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem run_at_affordable_prefix (p q w z: List Bool) (j:ℕ)
    (same:p.length=q.length) (a b:ℚ) (apos:0≤a) (bpos:0≤b)
    (gap : 1≤|3*2^p.length*(3708-a*flat p+b*flat q)|)
    (capL:a*3^(odds p+odds w)≤3^29) (capU:b*3^(odds q+odds z)≤3^29)
    (fund: (2:ℚ)^(p++(List.replicate j false++w)).length *
       |3708-a*weight (p++(List.replicate j false++w))+b*weight (q++(List.replicate j false++z))|
       ≤96645817932237) : j≤49 := by
  let fullL:=weight (p++(List.replicate j false++w))
  let fullU:=weight (q++(List.replicate j false++z))
  let pow2:ℚ:=2^(p.length+j)
  have left := scaled_even_run a apos p w j capL
  have right := scaled_even_run b bpos q z j capU
  rw [←same] at right
  have pw : pow2≤(2:ℚ)^(p++(List.replicate j false++w)).length :=
    pow_le_pow_right₀ (by norm_num) (by simp)
  have cost : |pow2*(3708-a*fullL+b*fullU)|≤96645817932237 := by
    rw [abs_mul,abs_of_nonneg (show 0≤pow2 by dsimp [pow2];positivity)]
    exact (mul_le_mul_of_nonneg_right pw (abs_nonneg _)).trans fund
  apply ceiling j (3*2^p.length*(3708-a*flat p+b*flat q)) _ _ _ gap _ cost left right
  dsimp [pow2,fullL,fullU]
  rw [pow_add];ring

#print axioms at_physical_prefix
#print axioms run_at_affordable_prefix
end CollatzConjecture.HeightOneInverseWordPhysicalGap
