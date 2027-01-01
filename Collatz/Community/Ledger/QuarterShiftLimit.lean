import Mathlib

/-!
# Quarter-shift part (2): growth limit from explicit hypotheses

Item (1) (survivors are `3 mod 4`, `Ahat(u+2^(H-2)) = -i Ahat(u)`, quarter-shift
invariance of `|Ahat|`) is `SurvivorCharacterSums.survivors_quarter_shift` /
`ahat_quarter_shift`. Here: given `J_H(4) ≥ W_{H-34}` and
`W_N ≥ c 2^(hN) N^(-3/2)` with `c > 0`, `h < 1`, the ratio
`J_H(4) / (2^((2h-1)H) H^(-1))` tends to infinity.
-/

open Filter Topology

namespace CollatzConjecture.QuarterShiftLimit

theorem two_pow_mul_rpow_tendsto (h : ℝ) (hh : h < 1) :
    Tendsto (fun x : ℝ => (2:ℝ) ^ ((1 - h) * x) * x ^ (-(1/2:ℝ))) atTop atTop := by
  have hb : 0 < Real.log 2 * (1 - h) := mul_pos (Real.log_pos one_lt_two) (by linarith)
  refine (tendsto_exp_mul_div_rpow_atTop (1/2) _ hb).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_def_of_pos two_pos, Real.rpow_neg hx.le, div_eq_mul_inv]
  first
    | rw [mul_assoc (Real.log 2)]
    | (congr 2; ring)
    | ring_nf

theorem J_ratio_tendsto (J W : ℕ → ℝ) (c h : ℝ) (hc : 0 < c) (hh : h < 1)
    (hJ : ∀ H : ℕ, 35 ≤ H → W (H - 34) ≤ J H)
    (hW : ∀ N : ℕ, 1 ≤ N → c * (2:ℝ) ^ (h * N) * (N:ℝ) ^ (-(3/2:ℝ)) ≤ W N) :
    Tendsto (fun H : ℕ => J H / ((2:ℝ) ^ ((2*h - 1) * H) * (H:ℝ) ^ (-1:ℝ)))
      atTop atTop := by
  have hK : 0 < c * (2:ℝ) ^ (-34*h) := mul_pos hc (by positivity)
  have hL : Tendsto (fun H : ℕ => c * (2:ℝ) ^ (-34*h) *
      ((2:ℝ) ^ ((1 - h) * (H:ℝ)) * (H:ℝ) ^ (-(1/2:ℝ)))) atTop atTop :=
    ((two_pow_mul_rpow_tendsto h hh).comp tendsto_natCast_atTop_atTop).const_mul_atTop hK
  refine tendsto_atTop_mono' atTop ?_ hL
  filter_upwards [eventually_ge_atTop 35] with H hH
  have h35 : (35:ℝ) ≤ H := by exact_mod_cast hH
  have hx : (0:ℝ) < H := by linarith
  have hpos : (0:ℝ) < (H:ℝ) - 34 := by linarith
  have hN : ((H - 34 : ℕ) : ℝ) = (H:ℝ) - 34 := by
    rw [Nat.cast_sub (by omega : 34 ≤ H)]; try norm_num
  have hD : 0 < (2:ℝ) ^ ((2*h - 1) * (H:ℝ)) * (H:ℝ) ^ (-1:ℝ) := by positivity
  rw [le_div_iff₀ hD]
  have h1 := hW (H - 34) (by omega)
  have h2 := hJ H hH
  rw [hN] at h1
  have e1 : (2:ℝ) ^ (-34*h) * (2:ℝ) ^ ((1 - h) * (H:ℝ)) * (2:ℝ) ^ ((2*h - 1) * (H:ℝ))
      = (2:ℝ) ^ (h * ((H:ℝ) - 34)) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
  have e2 : (H:ℝ) ^ (-(1/2:ℝ)) * (H:ℝ) ^ (-1:ℝ) = (H:ℝ) ^ (-(3/2:ℝ)) := by
    rw [← Real.rpow_add hx]; congr 1; norm_num
  have e3 : (H:ℝ) ^ (-(3/2:ℝ)) ≤ ((H:ℝ) - 34) ^ (-(3/2:ℝ)) := by
    rw [Real.rpow_neg hx.le, Real.rpow_neg hpos.le]
    have hle : ((H:ℝ) - 34) ^ (3/2:ℝ) ≤ (H:ℝ) ^ (3/2:ℝ) :=
      Real.rpow_le_rpow hpos.le (by linarith) (by norm_num)
    have hp : 0 < ((H:ℝ) - 34) ^ (3/2:ℝ) := by positivity
    first
      | exact inv_anti₀ hp hle
      | exact inv_le_inv_of_le hp hle
  have e4 : c * (2:ℝ) ^ (-34*h) * ((2:ℝ) ^ ((1 - h) * (H:ℝ)) * (H:ℝ) ^ (-(1/2:ℝ))) *
      ((2:ℝ) ^ ((2*h - 1) * (H:ℝ)) * (H:ℝ) ^ (-1:ℝ))
      = c * ((2:ℝ) ^ (-34*h) * (2:ℝ) ^ ((1 - h) * (H:ℝ)) * (2:ℝ) ^ ((2*h - 1) * (H:ℝ))) *
        ((H:ℝ) ^ (-(1/2:ℝ)) * (H:ℝ) ^ (-1:ℝ)) := by ring
  rw [e4, e1, e2]
  have hc2 : 0 ≤ c * (2:ℝ) ^ (h * ((H:ℝ) - 34)) := by positivity
  calc c * (2:ℝ) ^ (h * ((H:ℝ) - 34)) * (H:ℝ) ^ (-(3/2:ℝ))
      ≤ c * (2:ℝ) ^ (h * ((H:ℝ) - 34)) * ((H:ℝ) - 34) ^ (-(3/2:ℝ)) :=
        mul_le_mul_of_nonneg_left e3 hc2
    _ ≤ W (H - 34) := h1
    _ ≤ J H := h2

end CollatzConjecture.QuarterShiftLimit
