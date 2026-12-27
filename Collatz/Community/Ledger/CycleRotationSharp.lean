import Mathlib

/-!
# Cycle rotation and block-average bounds (n-1b89fd9873)

Formalizes the core inequalities of `n-1b89fd9873` (cycle linear form `1/3 → 5/18 → 1/(6 ln 2)`).
No `sorry`, no axioms beyond standard, no `native_decide`.
-/

namespace CycleRotationSharp

open Real Finset

/-- Isolated step (`L = 0`), sharp form: if `4m ≤ 3x₀ + 1` with `m > 1/4`, then
`m / x₀ ≤ 3m / (4m - 1)`, with equality at `3x₀ + 1 = 4m`. -/
theorem isolated_step_ratio_le {m x0 : ℝ} (hm : 1 / 4 < m)
    (hx : 0 < x0) (hstep : 4 * m ≤ 3 * x0 + 1) :
    m / x0 ≤ 3 * m / (4 * m - 1) := by
  rw [div_le_div_iff₀ hx (by linarith)]
  nlinarith

/-- `3m / (4m - 1) ≤ 5/6` exactly when `m ≥ 5/2` (for `m > 1/4`). -/
theorem three_m_ratio_le_five_sixths_iff {m : ℝ} (hm : 1 / 4 < m) :
    3 * m / (4 * m - 1) ≤ 5 / 6 ↔ 5 / 2 ≤ m := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Isolated step ratio bound: if `m ≥ 5/2` and `4m ≤ 3x₀ + 1`, then `m / x₀ ≤ 5/6`.
The threshold is sharp: at `m = 2`, `x₀ = 7/3` gives `m / x₀ = 6/7 > 5/6`. -/
theorem isolated_step_ratio_le_five_sixths {m x0 : ℝ} (hm : 5 / 2 ≤ m)
    (hx : 0 < x0) (hstep : 4 * m ≤ 3 * x0 + 1) :
    m / x0 ≤ 5 / 6 :=
  (isolated_step_ratio_le (by linarith) hx hstep).trans
    ((three_m_ratio_le_five_sixths_iff (by linarith)).mpr hm)

/-- The threshold `m ≥ 5/2` cannot be lowered to `m = 2`. -/
theorem isolated_step_threshold_sharp :
    4 * (2 : ℝ) ≤ 3 * (7 / 3) + 1 ∧ (5 : ℝ) / 6 < 2 / (7 / 3) := by norm_num

/-- Run-of-ones block sum bound (`L ≥ 1`).
If `x r ≥ (3/2)^r * m` for `0 ≤ r ≤ L`, then `∑ r ∈ range (L+1), m / x r ≤ (5/6) * (L + 1)`. -/
theorem block_sum_le_five_sixths_mul {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 < m)
    {x : ℕ → ℝ} (hx : ∀ r ∈ range (L + 1), (3 / 2 : ℝ) ^ r * m ≤ x r) :
    ∑ r ∈ range (L + 1), m / x r ≤ (5 / 6 : ℝ) * (L + 1) := by
  have hterm : ∑ r ∈ range (L + 1), m / x r ≤ ∑ r ∈ range (L + 1), (2 / 3 : ℝ) ^ r := by
    apply Finset.sum_le_sum
    intro r hr
    have hpow_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ r := by positivity
    have hxr : (3 / 2 : ℝ) ^ r * m ≤ x r := hx r hr
    have hxr_pos : 0 < x r := lt_of_lt_of_le (by positivity) hxr
    calc m / x r ≤ m / ((3 / 2 : ℝ) ^ r * m) :=
          div_le_div_of_nonneg_left hm.le (by positivity) hxr
      _ = ((3 / 2 : ℝ) ^ r)⁻¹ := by field_simp [hm.ne']
      _ = (2 / 3 : ℝ) ^ r := by
          rw [← inv_pow]
          norm_num
  have hgeom : ∀ n : ℕ, ∑ r ∈ range n, (2 / 3 : ℝ) ^ r = 3 * (1 - (2 / 3 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  have havg : 3 * (1 - (2 / 3 : ℝ) ^ (L + 1)) ≤ (5 / 6 : ℝ) * (L + 1) := by
    rcases eq_or_lt_of_le hL with rfl | hgt
    · norm_num
    · rcases eq_or_lt_of_le (show 2 ≤ L from hgt) with rfl | hgt2
      · norm_num
      · have hpow_nn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (L + 1) := by positivity
        have hL3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 3 ≤ L from hgt2)
        linarith
  calc ∑ r ∈ range (L + 1), m / x r
      ≤ ∑ r ∈ range (L + 1), (2 / 3 : ℝ) ^ r := hterm
    _ = 3 * (1 - (2 / 3 : ℝ) ^ (L + 1)) := hgeom (L + 1)
    _ ≤ (5 / 6 : ℝ) * (L + 1) := havg

/-- Cycle defect sum bound (Eliahou form).
For any `K : ℕ`, `k > 0`, `m > 0`, and `x i > 0` for `i < K`,
`∑ i ∈ range K, log (1 + k / (3 * x i)) ≤ (k / (3 * m)) * ∑ i ∈ range K, m / x i`. -/
theorem cycle_defect_le_sum_inv {K : ℕ} {k m : ℝ} (hk : 0 < k) (hm : 0 < m)
    {x : ℕ → ℝ} (hx : ∀ i ∈ range K, 0 < x i) :
    ∑ i ∈ range K, Real.log (1 + k / (3 * x i)) ≤
      (k / (3 * m)) * ∑ i ∈ range K, m / x i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hxi : 0 < x i := hx i hi
  have hlog : Real.log (1 + k / (3 * x i)) ≤ k / (3 * x i) := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + k / (3 * x i))
    linarith
  have heq : k / (3 * m) * (m / x i) = k / (3 * x i) := by
    field_simp [hm.ne', hxi.ne']
  rw [heq]
  exact hlog

/-- Exact pointwise rotation weight bound (`n-1b89fd9873` (B)).
If `m > 0`, `m ≤ x`, and `m * 2^w ≤ x ≤ m * 2^(w + ε)` where `w = jβ - V` with `V ∈ ℤ`, then
`m / x ≤ 2^ε * 2^{-Int.fract (jβ + ε)}`. -/
theorem rotation_weight_bound {m x jβ ε : ℝ} {V : ℤ}
    (hm : 0 < m) (hxm : m ≤ x)
    (hw : m * (2 : ℝ) ^ (jβ - V) ≤ x)
    (hup : x ≤ m * (2 : ℝ) ^ (jβ - V + ε)) :
    m / x ≤ (2 : ℝ) ^ ε * (2 : ℝ) ^ (-Int.fract (jβ + ε)) := by
  have hfr_le : Int.fract (jβ + ε) = (jβ + ε) - ⌊jβ + ε⌋ := rfl
  have h0_le : 0 ≤ Int.fract (jβ + ε) := Int.fract_nonneg _
  have h1_lt : Int.fract (jβ + ε) < 1 := Int.fract_lt_one _
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  have hw_ge : -ε ≤ jβ - V := by
    have h1 : m * (2 : ℝ) ^ (0 : ℝ) ≤ m * (2 : ℝ) ^ (jβ - V + ε) := by
      rw [Real.rpow_zero, mul_one]
      exact le_trans hxm hup
    have h2 : (2 : ℝ) ^ (0 : ℝ) ≤ (2 : ℝ) ^ (jβ - V + ε) :=
      le_of_mul_le_mul_left h1 hm
    have h3 : (0 : ℝ) ≤ jβ - V + ε := (Real.rpow_le_rpow_left_iff h2gt1).mp h2
    linarith
  have hz : jβ - V = (Int.fract (jβ + ε) - ε) + ((⌊jβ + ε⌋ - V : ℤ) : ℝ) := by
    rw [hfr_le]; push_cast; ring
  have hz_nn : (0 : ℤ) ≤ ⌊jβ + ε⌋ - V := by
    have hz_gt : (-1 : ℝ) < ((⌊jβ + ε⌋ - V : ℤ) : ℝ) := by linarith
    have : (-1 : ℤ) < ⌊jβ + ε⌋ - V := by exact_mod_cast hz_gt
    omega
  have hexp : Int.fract (jβ + ε) - ε ≤ jβ - V := by
    rw [hz]
    have : (0 : ℝ) ≤ ((⌊jβ + ε⌋ - V : ℤ) : ℝ) := by exact_mod_cast hz_nn
    linarith
  have hpow_le : (2 : ℝ) ^ (Int.fract (jβ + ε) - ε) ≤ (2 : ℝ) ^ (jβ - V) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hm_le : m * (2 : ℝ) ^ (Int.fract (jβ + ε) - ε) ≤ x :=
    le_trans (mul_le_mul_of_nonneg_left hpow_le hm.le) hw
  calc m / x ≤ m / (m * (2 : ℝ) ^ (Int.fract (jβ + ε) - ε)) :=
        div_le_div_of_nonneg_left hm.le (by positivity) hm_le
    _ = (2 : ℝ) ^ (-(Int.fract (jβ + ε) - ε)) := by
        rw [Real.rpow_neg h2pos.le]
        field_simp [hm.ne']
    _ = (2 : ℝ) ^ (ε + (-Int.fract (jβ + ε))) := by congr 1; ring
    _ = (2 : ℝ) ^ ε * (2 : ℝ) ^ (-Int.fract (jβ + ε)) := Real.rpow_add h2pos _ _

/-- Sharp constant ordering `1 / (6 * log 2) < 24046/100000 < 5/18 < 1/3`. -/
theorem rotation_constant_lt_five_eighteenths :
    1 / (6 * Real.log 2) < (24046 : ℝ) / 100000 ∧
    (24046 : ℝ) / 100000 < 5 / 18 ∧
    (5 : ℝ) / 18 < 1 / 3 := by
  have hlog : (69314 : ℝ) / 100000 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hpos : (0 : ℝ) < 6 * Real.log 2 := by linarith
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [div_lt_div_iff₀ hpos (by norm_num)]
  linarith

end CycleRotationSharp
