import Mathlib.Tactic
namespace CollatzConjecture.WalletFaultEqualSlope
/-- At equal affine slopes the large initial labels cancel. -/
theorem difference {x y c u v k:ℝ} {i h:ℕ} (uc:0≤u) (vc:0≤v)
    (uCap:u≤k) (vCap:v≤9*k+1)
    (low:(2:ℝ)^i*x=3^h*(c+u))
    (hi:9*(2:ℝ)^i*y=3^h*(9*c-1+v)):
    (2:ℝ)^i*|y-x|≤3^h*(2*k+1):=by
  have eq: (2:ℝ)^i*|y-x|=|(2:ℝ)^i*(y-x)|:=by rw [abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤2^i)]
  rw [eq,abs_le]
  constructor
  · have r:(0:ℝ)≤3^h:=by positivity
    nlinarith only [low,hi,mul_nonneg r vc,mul_nonneg r (sub_nonneg.mpr uCap),mul_nonneg r (le_trans uc uCap),r]
  · have r:(0:ℝ)≤3^h:=by positivity
    nlinarith only [low,hi,mul_nonneg r (sub_nonneg.mpr vCap),mul_nonneg r uc,mul_nonneg r (le_trans uc uCap),r]
theorem holding {d z:ℤ} {h i l:ℕ} {k:ℝ} (ne:z≠0) (div:d=2^l*z)
    (bound:(2:ℝ)^i*|(d:ℝ)|≤3^h*k):(2:ℝ)^(i+l)≤3^h*k:=by
  have az:(1:ℝ)≤|(z:ℝ)|:=by
    rcases lt_or_gt_of_ne ne with s|s
    · rw [abs_of_neg (by exact_mod_cast s)];exact_mod_cast (by omega:1≤ -z)
    · rw [abs_of_pos (by exact_mod_cast s)];exact_mod_cast (by omega:1≤z)
  have cast:(d:ℝ)=2^l*(z:ℝ):=by exact_mod_cast div
  rw [cast,abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤2^l),←mul_assoc] at bound
  rw [pow_add]
  exact (le_mul_of_one_le_right (by positivity) az).trans bound
#print axioms difference
#print axioms holding
end CollatzConjecture.WalletFaultEqualSlope
