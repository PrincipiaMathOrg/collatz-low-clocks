import Mathlib

/-!
# `D = j ln 2 - o ln 3` from an explicit Rhin-type hypothesis

`HRhin` : for every integer `q ≥ 1` and every integer `m`,
`0.0001 · q^(-13.3) ≤ |q · log₃ 2 - m|` (i.e. `dist(q log₃ 2, ℤ) ≥ 0.0001 q^(-13.3)`).
It is carried as a hypothesis (Rhin 1987 is not formalized).

* `D_bound_j` : `j ≥ 1` ⇒ `0.0001 · ln 3 · j^(-13.3) ≤ |j ln 2 - o ln 3|` (direct).
* `D_bound_o` : `o ≥ 1` ⇒ `0.0001 · ln 3 · ((5/2) o)^(-13.3) ≤ |j ln 2 - o ln 3|`, every integer `j`.

The bound with `o^(-13.3)` in place of `((5/2) o)^(-13.3)` does not follow from `HRhin` this way:
the hypothesis is indexed by the multiplier `q = j` of `log₃ 2`, and the relevant `j` are near
`o / log₃ 2 ≈ 1.585 o > o`, so `j^(-13.3) < o^(-13.3)`. The factor `(5/2)^(-13.3)` covers
`j ≤ (5/2) o`, which holds whenever `|j log₃ 2 - o| < 1/2` (since `log₃ 2 > 3/5`).
-/

namespace CollatzConjecture.RhinDBound

open Real

def HRhin : Prop :=
  ∀ q m : ℤ, 1 ≤ q → (0.0001 : ℝ) * (q : ℝ) ^ (-13.3 : ℝ) ≤ |(q : ℝ) * logb 3 2 - m|

theorem p_gt : (3 : ℝ) / 5 < logb 3 2 := by
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have key := log_lt_log (by norm_num) (show (3 : ℝ) ^ 3 < 2 ^ 5 by norm_num)
  rw [log_pow, log_pow] at key
  push_cast at key
  rw [logb, lt_div_iff₀ h3]
  linarith

theorem abs_eq (j o : ℤ) :
    |(j : ℝ) * log 2 - o * log 3| = log 3 * |(j : ℝ) * logb 3 2 - o| := by
  have hL : 0 < log 3 := log_pos (by norm_num)
  have h2 : log 2 = logb 3 2 * log 3 := by rw [logb, div_mul_cancel₀ _ hL.ne']
  rw [h2, show (j : ℝ) * (logb 3 2 * log 3) - o * log 3 = log 3 * (j * logb 3 2 - o) by ring,
    abs_mul, abs_of_pos hL]

theorem D_bound_j (H : HRhin) (j o : ℤ) (hj : 1 ≤ j) :
    0.0001 * log 3 * (j : ℝ) ^ (-13.3 : ℝ) ≤ |(j : ℝ) * log 2 - o * log 3| := by
  have hL : 0 < log 3 := log_pos (by norm_num)
  calc 0.0001 * log 3 * (j : ℝ) ^ (-13.3 : ℝ)
        = log 3 * (0.0001 * (j : ℝ) ^ (-13.3 : ℝ)) := by ring
    _ ≤ log 3 * |(j : ℝ) * logb 3 2 - o| := mul_le_mul_of_nonneg_left (H j o hj) hL.le
    _ = |(j : ℝ) * log 2 - o * log 3| := (abs_eq j o).symm

theorem rpow_neg_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    y ^ (-13.3 : ℝ) ≤ x ^ (-13.3 : ℝ) := by
  rw [Real.rpow_neg hx.le, Real.rpow_neg (hx.le.trans hxy)]
  have h1 : 0 < x ^ (13.3 : ℝ) := Real.rpow_pos_of_pos hx _
  have h2 : x ^ (13.3 : ℝ) ≤ y ^ (13.3 : ℝ) := Real.rpow_le_rpow hx.le hxy (by norm_num)
  first
    | exact inv_anti₀ h1 h2
    | exact inv_le_inv_of_le h1 h2
    | exact (inv_le_inv₀ (h1.trans_le h2) h1).mpr h2

theorem D_bound_o (H : HRhin) (j o : ℤ) (ho : 1 ≤ o) :
    0.0001 * log 3 * ((5 / 2 : ℝ) * o) ^ (-13.3 : ℝ) ≤ |(j : ℝ) * log 2 - o * log 3| := by
  have hL : 0 < log 3 := log_pos (by norm_num)
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have ho' : (1 : ℝ) ≤ o := by exact_mod_cast ho
  have hX0 : 0 ≤ ((5 / 2 : ℝ) * o) ^ (-13.3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hX1 : ((5 / 2 : ℝ) * o) ^ (-13.3 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  rcases le_or_gt j 0 with hj | hj
  · have hj' : (j : ℝ) ≤ 0 := by exact_mod_cast hj
    have hb : log 3 ≤ |(j : ℝ) * log 2 - o * log 3| := by
      rw [le_abs]
      right
      nlinarith
    nlinarith
  · have hD := D_bound_j H j o (by omega)
    rcases le_or_gt (1 / 2 : ℝ) |(j : ℝ) * logb 3 2 - o| with hbig | hsmall
    · rw [abs_eq j o]
      nlinarith [mul_le_mul_of_nonneg_left hbig hL.le, mul_le_mul_of_nonneg_left hX1 hL.le]
    · have hlt := (abs_lt.mp hsmall).2
      have hp := p_gt
      have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
      have hjo : (j : ℝ) ≤ 5 / 2 * o := by nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left (rpow_neg_anti hjpos hjo)
        (mul_pos (by norm_num) hL).le) hD

end CollatzConjecture.RhinDBound
