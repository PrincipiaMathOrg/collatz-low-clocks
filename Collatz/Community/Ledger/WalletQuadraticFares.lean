import Mathlib
namespace CollatzConjecture.WalletQuadraticFares
noncomputable section
def g (x:ℝ):ℝ:=min x (Real.sqrt x)
def charge (x:ℝ):ℝ:=if 1≤x then 1/x else 0
def usage:ℕ→ℝ→ℝ
  | 0,_=>0
  | n+1,x=>charge x+(usage n (x/2)+usage n (3*x/2))/2
private theorem half (x:ℝ) (pos:0≤x):
    (Real.sqrt (x/2)+Real.sqrt (3*x/2))/2≤(29/30)*Real.sqrt x:=by
  have su:Real.sqrt 3≤1733/1000:=by nlinarith [Real.sq_sqrt (by norm_num:0≤(3:ℝ)),Real.sqrt_nonneg 3]
  have sl:1414/1000≤Real.sqrt 2:=by nlinarith [Real.sq_sqrt (by norm_num:0≤(2:ℝ)),Real.sqrt_nonneg 2]
  rw [Real.sqrt_div pos,Real.sqrt_div (by positivity),Real.sqrt_mul (by norm_num:0≤(3:ℝ))]
  have root:0<Real.sqrt 2:=by positivity
  apply (div_le_iff₀ (by norm_num:0<(2:ℝ))).mpr
  rw [←add_div,div_le_iff₀ root]
  nlinarith only [mul_nonneg (Real.sqrt_nonneg x) (show 0≤29/15*Real.sqrt 2-(1+Real.sqrt 3) by linarith)]
theorem step {x:ℝ} (pos:0<x):
    charge x+30*(g (x/2)+g (3*x/2))/2≤30*g x:=by
  by_cases h:1≤x
  · have sx:1≤Real.sqrt x:=by simpa using Real.sqrt_le_sqrt h
    have sq:=Real.sq_sqrt pos.le
    have low:Real.sqrt x≤x:=by nlinarith only [sq,mul_nonneg (Real.sqrt_nonneg x) (by linarith : 0≤Real.sqrt x-1)]
    rw [charge,if_pos h,show g x=Real.sqrt x from min_eq_right low]
    have cost:1/x≤1:=(div_le_one pos).mpr h
    have hs:=half x pos.le
    have a:=min_le_right (x/2) (Real.sqrt (x/2))
    have b:=min_le_right (3*x/2) (Real.sqrt (3*x/2))
    unfold g;linarith
  · have sx:=Real.sqrt_nonneg x
    have sq:=Real.sq_sqrt pos.le
    have sx1:Real.sqrt x≤1:=by simpa using Real.sqrt_le_sqrt (le_of_not_ge h)
    have tiny:x≤Real.sqrt x:=by nlinarith only [sq,mul_nonneg sx (show 0≤1-Real.sqrt x by linarith)]
    rw [charge,if_neg h,show g x=x from min_eq_left tiny]
    unfold g;linarith only [min_le_left (x/2) (Real.sqrt (x/2)),min_le_left (3*x/2) (Real.sqrt (3*x/2))]
theorem total {x:ℝ} (pos:0<x) (n:ℕ):usage n x≤30*g x:=by
  induction n generalizing x with
  | zero=>unfold usage g;have:=Real.sqrt_nonneg x;positivity
  | succ n ih=>
    have lo:=ih (x:=x/2) (by positivity);have hi:=ih (x:=3*x/2) (by positivity)
    unfold usage;linarith only [lo,hi,step pos]
theorem quadratic {t:ℝ} (tp:0<t) (n:ℕ):usage n (1/t)/t≤30/t^2:=by
  have a:usage n (1/t)≤30*(1/t):=(total (by positivity) _).trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num))
  apply (div_le_iff₀ tp).mpr
  calc
    _≤30*(1/t):=a
    _=_:=by field_simp
#print axioms step
#print axioms quadratic
end
end CollatzConjecture.WalletQuadraticFares
