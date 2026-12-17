import Collatz.Community.Ledger.HeightOneInverseWordTail
import Mathlib.Tactic.LinearCombination

namespace CollatzConjecture.HeightOneInverseWordEvenError
open HeightOneInverseWordTail

def flat (p : List Bool) : ℚ := weight p + 3^odds p / 2^p.length

theorem even_tail (j:ℕ) (w:List Bool) :
    (weight (List.replicate j false ++ w)-1)*(2:ℚ)^j = weight w-1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,weight_cons_false,pow_succ]
    linarith only [show ((1+weight (List.replicate j false ++ w))/2-1) *
      ((2:ℚ)^j*2) = (weight (List.replicate j false ++ w)-1)*2^j by ring,ih]

theorem at_even_run (p w : List Bool) (j:ℕ) :
    (weight (p ++ (List.replicate j false ++ w)) - flat p) * (2:ℚ)^(p.length+j) =
    3^odds p*(weight w-1) := by
  rw [weight_append,flat,pow_add]
  calc
    _ = 3^odds p*((weight (List.replicate j false++w)-1)*2^j) := by field_simp;ring
    _ = _ := by rw [even_tail]

theorem absolute_tail (w:List Bool) : |weight w - 1| ≤ (3:ℚ)^odds w := by
  have one : (1:ℚ)≤3^odds w := one_le_pow₀ (by norm_num)
  have grow : ((3:ℚ)/2)^odds w≤3^odds w := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have pos := weight_nonneg w
  have up := (weight_le w).trans grow
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem scaled_even_run (a:ℚ) (positive:0≤a) (p w:List Bool) (j:ℕ)
    (cap:a*3^(odds p+odds w)≤3^29) :
    |a*(weight (p ++ (List.replicate j false ++ w)) - flat p)*(2:ℚ)^(p.length+j)|≤3^29 := by
  rw [mul_assoc,at_even_run,←mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg positive (by positivity))]
  calc _ ≤ (a*3^odds p) * 3^odds w := mul_le_mul_of_nonneg_left (absolute_tail _) (by positivity)
       _ = a*3^(odds p+odds w) := by rw [pow_add,mul_assoc]
       _ ≤ _ := cap

theorem ceiling (j:ℕ) (offset finite left right:ℚ) (nonzero:1≤|offset|)
    (identity:(2:ℚ)^j*offset=3*(finite+left-right))
    (price:|finite|≤96645817932237) (l:|left|≤3^29) (u:|right|≤3^29) : j≤49 := by
  have pos : 0≤(2:ℚ)^j := by positivity
  have h : (2:ℚ)^j ≤ 3*(96645817932237+2*3^29) := calc
    _ ≤ (2:ℚ)^j*|offset| := by simpa using mul_le_mul_of_nonneg_left nonzero pos
    _ = |(2:ℚ)^j*offset| := by rw [abs_mul,abs_of_nonneg pos]
    _ = 3*|finite+left-right| := by rw [identity,abs_mul];norm_num
    _ ≤ 3*(96645817932237+2*3^29) := by
      have p:=abs_add_le finite left
      have q:=abs_sub (finite+left) right
      linarith
  by_contra! hj
  have up : (2:ℚ)^50≤2^j := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at h up
  linarith

end CollatzConjecture.HeightOneInverseWordEvenError
