import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite level-cover gauge bounds from fiber counts

Part `lean-dde373c21421`.  Abstract finite arithmetic: if
`N_r ≤ C * 2^r / sqrt r` for `r ≥ R`, then the level-cover cost
`N_r * 2^{-r} * phi(r)` tends to `0` for `phi = 1` and
`phi = r^{1/4}`, and is `≤ C` for `phi = sqrt r`.  Fiber
identities as finite sums.  Hausdorff measure itself is not
formalized.
-/

namespace CollatzConjecture.LevelCoverGaugeBounds

open Filter Topology

theorem pow_mul_zpow_neg (r : ℕ) :
    (2 : ℝ) ^ r * (2 : ℝ) ^ (-(r : ℤ)) = 1 := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  simp

/-- Cost bound for `phi = sqrt r`: `N_r * 2^{-r} * sqrt r ≤ C`. -/
theorem cost_sqrt_le {N : ℕ → ℝ} {C : ℝ} {R : ℕ}
    (hN : ∀ r ≥ R, N r ≤ C * 2 ^ r / Real.sqrt r)
    {r : ℕ} (hr : R ≤ r) (hr1 : 1 ≤ r) :
    N r * (2 : ℝ) ^ (-(r : ℤ)) * Real.sqrt r ≤ C := by
  have hsqrt : 0 < Real.sqrt r := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast hr1
  have h := hN r hr
  have hmul : N r * (2 : ℝ) ^ (-(r : ℤ)) * Real.sqrt r ≤
      (C * 2 ^ r / Real.sqrt r) * (2 : ℝ) ^ (-(r : ℤ)) * Real.sqrt r :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (by positivity)) (le_of_lt hsqrt)
  refine le_trans hmul ?_
  field_simp
  have hpow := pow_mul_zpow_neg r
  have : C * (2 : ℝ) ^ r * (2 : ℝ) ^ (-(r : ℤ)) = C := by
    rw [mul_assoc, hpow, mul_one]
  linarith [this]

/-- Pointwise cost bound `N_r * 2^{-r} ≤ C / sqrt r`. -/
theorem cost_one_le {N : ℕ → ℝ} {C : ℝ} {R : ℕ}
    (hN : ∀ r ≥ R, N r ≤ C * 2 ^ r / Real.sqrt r)
    {r : ℕ} (hr : R ≤ r) (hr1 : 1 ≤ r) :
    N r * (2 : ℝ) ^ (-(r : ℤ)) ≤ C / Real.sqrt r := by
  have hsqrt : 0 < Real.sqrt r := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast hr1
  have h := hN r hr
  have hmul : N r * (2 : ℝ) ^ (-(r : ℤ)) ≤
      (C * 2 ^ r / Real.sqrt r) * (2 : ℝ) ^ (-(r : ℤ)) :=
    mul_le_mul_of_nonneg_right h (by positivity)
  refine le_trans hmul ?_
  field_simp
  have hpow := pow_mul_zpow_neg r
  have : C * (2 : ℝ) ^ r * (2 : ℝ) ^ (-(r : ℤ)) = C := by
    rw [mul_assoc, hpow, mul_one]
  linarith [this]

theorem tendsto_const_div_sqrt (C : ℝ) :
    Tendsto (fun r : ℕ => C / Real.sqrt r) atTop (𝓝 0) := by
  apply Tendsto.div_atTop tendsto_const_nhds
  exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- Cost tends to `0` for `phi = 1`. -/
theorem cost_one_tendsto {N : ℕ → ℝ} {C : ℝ} {R : ℕ}
    (hNnn : ∀ r, 0 ≤ N r)
    (hN : ∀ r ≥ R, N r ≤ C * 2 ^ r / Real.sqrt r) :
    Tendsto (fun r : ℕ => N r * (2 : ℝ) ^ (-(r : ℤ))) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun r : ℕ => C / Real.sqrt r)
  · filter_upwards [eventually_ge_atTop (max R 1)] with r hr
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hNnn r) (by positivity))]
    exact cost_one_le hN (le_trans (le_max_left R 1) hr)
      (le_trans (le_max_right R 1) hr)
  · exact tendsto_const_div_sqrt C

/-- Cost tends to `0` for `phi = r^{1/4}`: pointwise bound
`N_r * 2^{-r} * r^{1/4} ≤ C / r^{1/4}` for large `r`, using
`sqrt r = r^{1/2} = r^{1/4} * r^{1/4}`. -/
theorem cost_quarter_tendsto {N : ℕ → ℝ} {C : ℝ} {R : ℕ}
    (hC : 0 ≤ C) (hNnn : ∀ r, 0 ≤ N r)
    (hN : ∀ r ≥ R, N r ≤ C * 2 ^ r / Real.sqrt r) :
    Tendsto (fun r : ℕ => N r * (2 : ℝ) ^ (-(r : ℤ)) *
      (r : ℝ) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
  apply squeeze_zero_norm'
    (a := fun r : ℕ => C / (r : ℝ) ^ ((1 : ℝ) / 4))
  · filter_upwards [eventually_ge_atTop (max R 1)] with r hr
    have hrR : R ≤ r := le_trans (le_max_left R 1) hr
    have hr1 : 1 ≤ r := le_trans (le_max_right R 1) hr
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
    have hquarter : (0 : ℝ) < (r : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_pos_of_pos hrpos _
    have hsqrt_eq : Real.sqrt r =
        (r : ℝ) ^ ((1 : ℝ) / 4) * (r : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hrpos]
      norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (mul_nonneg (hNnn r) (by positivity)) (le_of_lt hquarter))]
    have h1 := cost_one_le hN hrR hr1
    have h2 : N r * (2 : ℝ) ^ (-(r : ℤ)) * (r : ℝ) ^ ((1 : ℝ) / 4) ≤
        (C / Real.sqrt r) * (r : ℝ) ^ ((1 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hquarter)
    refine le_trans h2 ?_
    rw [hsqrt_eq]
    field_simp
    exact le_rfl
  · apply Tendsto.div_atTop tendsto_const_nhds
    have heq : (fun r : ℕ => (r : ℝ) ^ ((1 : ℝ) / 4)) =
        fun r : ℕ => Real.sqrt (Real.sqrt r) := by
      funext r
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity : (0:ℝ) ≤ r)]
      norm_num
    rw [heq]
    exact (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).comp
      tendsto_natCast_atTop_atTop

/-- Fiber identities: fibers each with exactly one top and one
second word give counts `A = number of fibers`,
`B = 2 * number of fibers`, as finite sums. -/
theorem fiber_counts {ι : Type*} (s : Finset ι) :
    (∑ _i ∈ s, 1) = s.card ∧ (∑ _i ∈ s, 2) = 2 * s.card := by
  constructor
  · simp
  · rw [Finset.sum_const, smul_eq_mul, mul_comm]

#print axioms cost_sqrt_le
#print axioms cost_one_tendsto
#print axioms cost_quarter_tendsto
#print axioms fiber_counts

end CollatzConjecture.LevelCoverGaugeBounds
