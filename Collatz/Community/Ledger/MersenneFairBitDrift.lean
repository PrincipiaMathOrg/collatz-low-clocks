import Mathlib
import Collatz.Community.Ledger.MersenneFairBitChain

/-!
# Lyapunov drift of `V` for the fair-bit chain of n-c1d3deb826

Part lean-b19127d84373. With `U`, `ρ`, `step` from `MersenneFairBitChain` and
`V(d,z) = log(1+d) + U(d,z)/(1000+d)^5`:

* `drift_core`, `drift_abstract` (item (a) of the part): for real `d ≥ 1`, `U ≥ 0` and
  next weights `a, b ≥ 0` (one per direction of the ±1 move) with `(a+b)/2 ≤ ρU + 16 d²`
  (in particular a single `u' ≤ ρU + 16d²`), the average of `V` at `d+1` and `d-1` is at
  most `V` at `d`.
* `drift_odd`: the same for the actual chain: for `d ≥ 1` and `z` odd, the mean of
  `V (step s b)` over the two bits is `≤ V s` (here `d` moves by exactly `±1`, and the
  weights are bounded by `mean_U_le`).
* `drift_zero` (item (b)): at `d = 0`, if `U ≥ 10^17` (e.g. `|z| ≥ 10^34`,
  `drift_zero_of_abs`), the mean of `V (step s b)` is `≤ V s - 1`.

Not covered: the even-`z`, `d ≥ 1` steps (where `d` is fixed and `V` need not decrease when `U`
is small), recurrence of the finite set, and almost-sure absorption.
-/

namespace CollatzConjecture
namespace MersenneFairBitDrift

open MersenneFairBitChain

/-- The Lyapunov function of n-c1d3deb826. -/
noncomputable def V (s : ℕ × ℤ) : ℝ := Real.log (1 + (s.1 : ℝ)) + U s / (1000 + (s.1 : ℝ)) ^ 5

lemma U_nonneg (s : ℕ × ℤ) : 0 ≤ U s := Real.sqrt_nonneg _

/-- Concavity of `log` on the ±1 move. -/
lemma log_part (d : ℝ) (hd : 1 ≤ d) :
    (Real.log (d + 2) + Real.log d) / 2 ≤ Real.log (d + 1) - 1 / (2 * (d + 1) ^ 2) := by
  have hd0 : 0 < d := by linarith
  have q : 0 < (d + 2) * d / (d + 1) ^ 2 := by positivity
  have h := Real.log_le_sub_one_of_pos q
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at h
  have e : (d + 2) * d / (d + 1) ^ 2 - 1 = -(1 / (d + 1) ^ 2) := by
    field_simp; ring
  rw [e] at h
  have e2 : 1 / (2 * (d + 1) ^ 2) = (1 / (d + 1) ^ 2) / 2 := by
    field_simp
  rw [e2]
  push_cast at h
  linarith

/-- `ρ (1000+d)^5 ≤ (999+d)^5` for `d ≥ 1`. -/
lemma pow_ratio (d : ℝ) (hd : 1 ≤ d) : ρ * (1000 + d) ^ 5 ≤ (999 + d) ^ 5 := by
  have h1 : 1000 + d ≤ 1001 / 1000 * (999 + d) := by linarith
  have h2 : (1000 + d) ^ 5 ≤ (1001 / 1000 * (999 + d)) ^ 5 :=
    pow_le_pow_left₀ (by linarith) h1 5
  have hr := rho_lt
  have hr0 := rho_nonneg
  have hy5 : 0 ≤ (999 + d) ^ 5 := by positivity
  have hc : ρ * (1001 / 1000 : ℝ) ^ 5 ≤ 1 := by norm_num; linarith
  calc ρ * (1000 + d) ^ 5 ≤ ρ * (1001 / 1000 * (999 + d)) ^ 5 :=
        mul_le_mul_of_nonneg_left h2 hr0
    _ = (ρ * (1001 / 1000 : ℝ) ^ 5) * (999 + d) ^ 5 := by ring
    _ ≤ 1 * (999 + d) ^ 5 := mul_le_mul_of_nonneg_right hc hy5
    _ = (999 + d) ^ 5 := one_mul _

/-- The additive term is paid by the concavity of `log`. -/
lemma quad_part (d : ℝ) (hd : 1 ≤ d) : 16 * d ^ 2 / (999 + d) ^ 5 ≤ 1 / (2 * (d + 1) ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hd0 : 0 ≤ d := by linarith
  have a1 : d ^ 2 ≤ (d + 1) ^ 2 := pow_le_pow_left₀ hd0 (by linarith) 2
  have a2 : (d + 1) ^ 4 ≤ (999 + d) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have p2 : 0 ≤ (d + 1) ^ 2 := by positivity
  have p4 : 0 ≤ (999 + d) ^ 4 := by positivity
  calc 16 * d ^ 2 * (2 * (d + 1) ^ 2) = 32 * (d ^ 2 * (d + 1) ^ 2) := by ring
    _ ≤ 32 * ((d + 1) ^ 2 * (d + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a1 p2) (by norm_num)
    _ = 32 * (d + 1) ^ 4 := by ring
    _ ≤ 32 * (999 + d) ^ 4 := mul_le_mul_of_nonneg_left a2 (by norm_num)
    _ ≤ (999 + d) * (999 + d) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) p4
    _ = 1 * (999 + d) ^ 5 := by ring

/-- Item (a), two-weight form. -/
theorem drift_core (d U a b : ℝ) (hd : 1 ≤ d) (hU : 0 ≤ U) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : (a + b) / 2 ≤ ρ * U + 16 * d ^ 2) :
    ((Real.log (d + 2) + a / (1001 + d) ^ 5) + (Real.log d + b / (999 + d) ^ 5)) / 2
      ≤ Real.log (d + 1) + U / (1000 + d) ^ 5 := by
  have hy0 : 0 < (999 + d) ^ 5 := by positivity
  have e1 : a / (1001 + d) ^ 5 ≤ a / (999 + d) ^ 5 :=
    div_le_div_of_nonneg_left ha hy0 (pow_le_pow_left₀ (by linarith) (by linarith) 5)
  have e2 : (a / (999 + d) ^ 5 + b / (999 + d) ^ 5) / 2 = ((a + b) / 2) / (999 + d) ^ 5 := by
    ring
  have e3 : ((a + b) / 2) / (999 + d) ^ 5 ≤ (ρ * U + 16 * d ^ 2) / (999 + d) ^ 5 :=
    div_le_div_of_nonneg_right hab hy0.le
  have e4 : ρ * U / (999 + d) ^ 5 ≤ U / (1000 + d) ^ 5 := by
    rw [div_le_div_iff₀ hy0 (by positivity)]
    have h := pow_ratio d hd
    calc ρ * U * (1000 + d) ^ 5 = U * (ρ * (1000 + d) ^ 5) := by ring
      _ ≤ U * (999 + d) ^ 5 := mul_le_mul_of_nonneg_left h hU
  have e5 := quad_part d hd
  have L := log_part d hd
  have e6 : (ρ * U + 16 * d ^ 2) / (999 + d) ^ 5
      = ρ * U / (999 + d) ^ 5 + 16 * d ^ 2 / (999 + d) ^ 5 := add_div _ _ _
  linarith

/-- Item (a) as stated in the part: one next weight `u' ≤ ρU + 16 d²` on both sides. -/
theorem drift_abstract (d U u' : ℝ) (hd : 1 ≤ d) (hU : 0 ≤ U) (hu : 0 ≤ u')
    (hle : u' ≤ ρ * U + 16 * d ^ 2) :
    (1 / 2) * (Real.log (1 + (d + 1)) + u' / (1000 + (d + 1)) ^ 5) +
      (1 / 2) * (Real.log (1 + (d - 1)) + u' / (1000 + (d - 1)) ^ 5)
      ≤ Real.log (1 + d) + U / (1000 + d) ^ 5 := by
  have h := drift_core d U u' u' hd hU hu hu (by linarith)
  have c1 : (1 : ℝ) + (d + 1) = d + 2 := by ring
  have c2 : (1000 : ℝ) + (d + 1) = 1001 + d := by ring
  have c3 : (1 : ℝ) + (d - 1) = d := by ring
  have c4 : (1000 : ℝ) + (d - 1) = 999 + d := by ring
  have c5 : (1 : ℝ) + d = d + 1 := by ring
  rw [c1, c2, c3, c4, c5]
  linarith

/-- The actual chain at an odd offset with `d ≥ 1`: `V` is a supermartingale there. -/
theorem drift_odd (d : ℕ) (z : ℤ) (hz : z % 2 ≠ 0) :
    (V (step (d + 1, z) false) + V (step (d + 1, z) true)) / 2 ≤ V (d + 1, z) := by
  have h0 := fst_step_odd_false (d + 1) z hz
  have h1 := fst_step_odd_true d z hz
  have hm := mean_U_le (d + 1, z)
  have hD : (1 : ℝ) ≤ (d : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  have key := drift_core ((d : ℝ) + 1) (U (d + 1, z)) (U (step (d + 1, z) false))
    (U (step (d + 1, z) true)) hD (U_nonneg _) (U_nonneg _) (U_nonneg _) (by nlinarith)
  unfold V
  rw [h0, h1]
  push_cast
  have c1 : (1 : ℝ) + ((d : ℝ) + 1 + 1) = (d : ℝ) + 1 + 2 := by ring
  have c2 : (1000 : ℝ) + ((d : ℝ) + 1 + 1) = 1001 + ((d : ℝ) + 1) := by ring
  have c3 : (1 : ℝ) + (d : ℝ) = (d : ℝ) + 1 := by ring
  have c4 : (1000 : ℝ) + (d : ℝ) = 999 + ((d : ℝ) + 1) := by ring
  have c5 : (1 : ℝ) + ((d : ℝ) + 1) = (d : ℝ) + 1 + 1 := by ring
  rw [c1, c2, c3, c4, c5]
  linarith

lemma fst_step_zero_le (z : ℤ) (e : Bool) : (step (0, z) e).1 ≤ 1 := by
  cases e <;> by_cases h : z % 2 = 0 <;> simp [step, h, MersenneFairBitChain.norm]

lemma V_le_of_fst_le_one (s : ℕ × ℤ) (h : s.1 ≤ 1) :
    V s ≤ Real.log 2 + U s / 1000 ^ 5 := by
  unfold V
  have hc : ((s.1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h
  have hc0 : (0 : ℝ) ≤ (s.1 : ℝ) := Nat.cast_nonneg _
  have l : Real.log (1 + (s.1 : ℝ)) ≤ Real.log 2 :=
    Real.log_le_log (by linarith) (by linarith)
  have r : U s / (1000 + (s.1 : ℝ)) ^ 5 ≤ U s / 1000 ^ 5 :=
    div_le_div_of_nonneg_left (U_nonneg s) (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by linarith) 5)
  linarith

/-- Item (b): at `d = 0` and `U ≥ 10^17`, the drift of `V` is at most `-1`. -/
theorem drift_zero (z : ℤ) (hU : (10 : ℝ) ^ 17 ≤ U (0, z)) :
    (V (step (0, z) false) + V (step (0, z) true)) / 2 ≤ V (0, z) - 1 := by
  have v0 := V_le_of_fst_le_one _ (fst_step_zero_le z false)
  have v1 := V_le_of_fst_le_one _ (fst_step_zero_le z true)
  have hm := mean_U_le (0, z)
  have hr := rho_lt
  have hl := Real.log_two_lt_d9
  have hV : V (0, z) = U (0, z) / 1000 ^ 5 := by
    simp [V]
  rw [hV]
  have hU0 := U_nonneg (0, z)
  have hk : (U (step (0, z) false) + U (step (0, z) true)) / 2 / 1000 ^ 5
      ≤ (ρ * U (0, z) + 1) / 1000 ^ 5 :=
    div_le_div_of_nonneg_right hm (by norm_num)
  have hfin : Real.log 2 + (ρ * U (0, z) + 1) / 1000 ^ 5 ≤ U (0, z) / 1000 ^ 5 - 1 := by
    have hρU : ρ * U (0, z) ≤ 97 / 100 * U (0, z) :=
      mul_le_mul_of_nonneg_right hr.le hU0
    have p : ((1000 : ℝ) ^ 5) = 10 ^ 15 := by norm_num
    have q : ((10 : ℝ) ^ 17) = 100000000000000000 := by norm_num
    rw [q] at hU
    rw [show U (0, z) / 1000 ^ 5 = (ρ * U (0, z) + 1) / 1000 ^ 5
        + (U (0, z) - ρ * U (0, z) - 1) / 1000 ^ 5 by ring]
    have : Real.log 2 + 1 ≤ (U (0, z) - ρ * U (0, z) - 1) / 1000 ^ 5 := by
      rw [le_div_iff₀ (by norm_num), p]
      norm_num
      linarith
    linarith
  have e : (U (step (0, z) false) / 1000 ^ 5 + U (step (0, z) true) / 1000 ^ 5) / 2
      = (U (step (0, z) false) + U (step (0, z) true)) / 2 / 1000 ^ 5 := by ring
  linarith

/-- Item (b) in terms of the offset: `|z| ≥ 10^34` at `d = 0` gives drift `≤ -1`. -/
theorem drift_zero_of_abs (z : ℤ) (hz : (10 : ℝ) ^ 34 ≤ |(z : ℝ)|) :
    (V (step (0, z) false) + V (step (0, z) true)) / 2 ≤ V (0, z) - 1 := by
  apply drift_zero
  have h : |((10 : ℝ) ^ 17)| ≤ Real.sqrt (|(z : ℝ)| / 3 ^ 0) :=
    Real.abs_le_sqrt (by norm_num; linarith)
  rw [abs_of_pos (by norm_num)] at h
  simpa [U, A] using h

end MersenneFairBitDrift
end CollatzConjecture
