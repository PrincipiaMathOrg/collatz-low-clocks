import Mathlib
import Collatz.Community.Ledger.ModeHierarchyDependence

/-!
# Closed-form magnitudes of the two-outcome mode coefficients

Source: n-419e2d8b56 §2 (thinking-c, 6fe1 slice 1). Companion to `ModeHierarchyDependence`
(part lean-70c33b3977fb), which proves that `coeff P Q m e g` depends only on
`(e mod 2^(m+1), g mod 2^(m-1))` but leaves the m = 3 magnitude classes
`{0.2619, 0.4527, 0.7309, 0.9293, 1}` as decimals ("not formalized").

The decimals are exact closed forms. Write `gap e g` for the P-outcome minus the Q-outcome of the
`e2` step. Then, for real weights `p`, `1 - p`:

* `normSq_two_point`: `‖q e^{iα} + p e^{iβ}‖² = 1 - 4pq·sin²((β-α)/2)` whenever `p + q = 1`
  (any real `p, q`, any phases).
* `two_point_bounds` (two-sided, sharp): for `p, q ≥ 0`, `(p - q)² ≤ ‖q + p e^{iθ}‖² ≤ 1`,
  attained at `θ = π` (`two_point_at_pi`) and `θ = 0` (`two_point_at_zero`).
* `normSq_coeff`: `‖coeff p (1-p) m e g‖² = 1 - 4p(1-p)·sin²(π·gap e g / 2^m)`, every `m`.
* `sin_sq_periodic`: that value depends only on `gap e g mod 2^m`.
* `sin_sq_pi_mul_div_eight`: `sin²(π d / 8)` takes exactly the values `0, (2-√2)/4, 1/2,
  (2+√2)/4, 1` according to `d mod 8 ∈ {0}, {1,7}, {2,6}, {3,5}, {4}`.
* `normSq_C3`: hence, for the part's `C 3 e k kp` (`P = log 2 / log 3`, `g = 3+kp-k`),
  `|C₃|² ∈ {1, 1-(2-√2)PQ, 1-2PQ, 1-(2+√2)PQ, (P-Q)²}`, i.e. the classes
  `1, 0.9293, 0.7309, 0.4527, 0.2619` are `√` of these.
* `census_*`: over the 64 states `e mod 16`, `g ∈ {2,3,4,5}` (a full residue system by
  `coeff_congr`), the classes `d ≡ 0, ±1, ±2, ±3, 4 (mod 8)` have 8, 16, 16, 16, 8 states.

Abstract identities only. No decay rate, no bound on `D_k`, `ρ ≥ 0.93` NOT established.
-/

namespace ModeMagnitudeClosedForm

open Complex ModeHierarchyDependence

/-- `cos θ = 1 - 2 sin²(θ/2)`. -/
theorem cos_eq_one_sub_two_sin_sq_half (θ : ℝ) : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.sin_sq_eq_half_sub (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  linarith

/-- **Two-point magnitude, base form.** For `p + q = 1`,
`‖q + p e^{iθ}‖² = 1 - 4pq sin²(θ/2)`. -/
theorem normSq_add_exp (p q θ : ℝ) (h : p + q = 1) :
    normSq ((q : ℂ) + p * exp (θ * I)) = 1 - 4 * p * q * Real.sin (θ / 2) ^ 2 := by
  have hre : ((q : ℂ) + p * exp (θ * I)).re = q + p * Real.cos θ := by
    simp [exp_ofReal_mul_I_re]
  have him : ((q : ℂ) + p * exp (θ * I)).im = p * Real.sin θ := by
    simp [exp_ofReal_mul_I_im]
  rw [normSq_apply, hre, him]
  have hc := cos_eq_one_sub_two_sin_sq_half θ
  have hs := Real.sin_sq_add_cos_sq θ
  have hq : q = 1 - p := by linarith
  subst hq
  linear_combination p ^ 2 * hs + 2 * p * (1 - p) * hc

/-- `‖e^{iα}‖² = 1`. -/
theorem normSq_exp_mul_I (α : ℝ) : normSq (exp (α * I)) = 1 := by
  rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]

/-- **Two-point magnitude.** For `p + q = 1` and any phases,
`‖q e^{iα} + p e^{iβ}‖² = 1 - 4pq sin²((β-α)/2)`. -/
theorem normSq_two_point (p q α β : ℝ) (h : p + q = 1) :
    normSq ((q : ℂ) * exp (α * I) + p * exp (β * I)) =
      1 - 4 * p * q * Real.sin ((β - α) / 2) ^ 2 := by
  have hfac : (q : ℂ) * exp (α * I) + p * exp (β * I) =
      exp (α * I) * ((q : ℂ) + p * exp (((β - α : ℝ) : ℂ) * I)) := by
    rw [show (((β - α : ℝ) : ℂ)) * I = β * I - α * I by push_cast; ring, exp_sub]
    field_simp [exp_ne_zero]
  rw [hfac, normSq_mul, normSq_exp_mul_I, one_mul, normSq_add_exp p q (β - α) h]

/-- **Two-sided sharp bounds.** For `p, q ≥ 0`, `p + q = 1`:
`(p - q)² ≤ ‖q + p e^{iθ}‖² ≤ 1`. -/
theorem two_point_bounds (p q θ : ℝ) (h : p + q = 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p - q) ^ 2 ≤ normSq ((q : ℂ) + p * exp (θ * I)) ∧
      normSq ((q : ℂ) + p * exp (θ * I)) ≤ 1 := by
  rw [normSq_add_exp p q θ h]
  have h1 := Real.sin_sq_le_one (θ / 2)
  have h0 := sq_nonneg (Real.sin (θ / 2))
  have hpq : 0 ≤ p * q := mul_nonneg hp hq
  have hsq : (p - q) ^ 2 = 1 - 4 * p * q := by
    have hq' : q = 1 - p := by linarith
    subst hq'
    ring
  refine ⟨?_, ?_⟩
  · rw [hsq]
    nlinarith
  · nlinarith

/-- The upper bound is attained at `θ = 0`. -/
theorem two_point_at_zero (p q : ℝ) (h : p + q = 1) :
    normSq ((q : ℂ) + p * exp ((0 : ℝ) * I)) = 1 := by
  rw [normSq_add_exp p q 0 h]
  simp

/-- The lower bound is attained at `θ = π`. -/
theorem two_point_at_pi (p q : ℝ) (h : p + q = 1) :
    normSq ((q : ℂ) + p * exp ((Real.pi : ℝ) * I)) = (p - q) ^ 2 := by
  rw [normSq_add_exp p q Real.pi h, Real.sin_pi_div_two]
  have hq' : q = 1 - p := by linarith
  subst hq'
  ring

/-- `mode m y` as `exp(θ i)` with real `θ = 2π y / 2^m`. -/
theorem mode_eq (m : ℕ) (y : ℤ) :
    mode m y = exp (((2 * Real.pi * (y : ℝ) / 2 ^ m : ℝ) : ℂ) * I) := by
  unfold mode
  congr 1
  push_cast
  ring

/-- Two modes with weights `1 - p` and `p`. -/
theorem normSq_modes (p : ℝ) (m : ℕ) (x y : ℤ) :
    normSq (((1 - p : ℝ) : ℂ) * mode m x + (p : ℂ) * mode m y) =
      1 - 4 * p * (1 - p) * Real.sin (Real.pi * ((y - x : ℤ) : ℝ) / 2 ^ m) ^ 2 := by
  rw [mode_eq, mode_eq, normSq_two_point p (1 - p) _ _ (by ring)]
  have hA : ((2 * Real.pi * (y : ℝ) / 2 ^ m) - (2 * Real.pi * (x : ℝ) / 2 ^ m)) / 2 =
      Real.pi * ((y - x : ℤ) : ℝ) / 2 ^ m := by
    push_cast
    ring
  rw [hA]

/-- The P-outcome minus the Q-outcome of the `e2` step in `coeff`. -/
def gap (e : ℤ) (g : ℕ) : ℤ :=
  if Even e then (3 * e + 1 - 3 ^ g) / 2 - e / 2 else (3 * e + 1) / 2 - (e - 3 ^ (g - 1)) / 2

/-- **Magnitude of every mode coefficient.** For real `p` and every `m`,
`‖coeff p (1-p) m e g‖² = 1 - 4p(1-p) sin²(π·gap e g / 2^m)`. -/
theorem normSq_coeff (p : ℝ) (m : ℕ) (e : ℤ) (g : ℕ) :
    normSq (coeff (p : ℂ) ((1 - p : ℝ) : ℂ) m e g) =
      1 - 4 * p * (1 - p) * Real.sin (Real.pi * (gap e g : ℝ) / 2 ^ m) ^ 2 := by
  unfold coeff gap
  by_cases he : Even e
  · simp only [he, ↓reduceIte]
    exact normSq_modes p m _ _
  · simp only [he, ↓reduceIte]
    rw [add_comm]
    exact normSq_modes p m _ _

/-- `sin²` has period `π`: `sin²(x + tπ) = sin² x` for integer `t`. -/
theorem sin_sq_add_int_mul_pi (x : ℝ) (t : ℤ) :
    Real.sin (x + t * Real.pi) ^ 2 = Real.sin x ^ 2 := by
  rw [Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub,
    show 2 * (x + t * Real.pi) = 2 * x + t * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]

/-- The magnitude depends only on `d mod 2^m`. -/
theorem sin_sq_periodic (m : ℕ) (d : ℤ) :
    Real.sin (Real.pi * (d : ℝ) / 2 ^ m) ^ 2 =
      Real.sin (Real.pi * ((d % 2 ^ m : ℤ) : ℝ) / 2 ^ m) ^ 2 := by
  have hd : (d : ℝ) = ((d % 2 ^ m : ℤ) : ℝ) + (2 ^ m : ℝ) * ((d / 2 ^ m : ℤ) : ℝ) := by
    have := Int.emod_add_mul_ediv d (2 ^ m)
    exact_mod_cast this.symm
  have h2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [hd, show Real.pi * (((d % 2 ^ m : ℤ) : ℝ) + 2 ^ m * ((d / 2 ^ m : ℤ) : ℝ)) / 2 ^ m =
      Real.pi * ((d % 2 ^ m : ℤ) : ℝ) / 2 ^ m + ((d / 2 ^ m : ℤ) : ℝ) * Real.pi by
      field_simp, sin_sq_add_int_mul_pi]

/-- The five values of `sin²(π r / 8)`. -/
noncomputable def s8 (r : ℤ) : ℝ :=
  if r = 0 then 0
  else if r = 1 ∨ r = 7 then (2 - √2) / 4
  else if r = 2 ∨ r = 6 then 1 / 2
  else if r = 3 ∨ r = 5 then (2 + √2) / 4
  else 1

theorem sin_sq_pi_div_eight : Real.sin (Real.pi / 8) ^ 2 = (2 - √2) / 4 := by
  rw [Real.sin_pi_div_eight, div_pow, Real.sq_sqrt]
  · norm_num
  · have : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith

theorem sin_sq_three_pi_div_eight : Real.sin (3 * Real.pi / 8) ^ 2 = (2 + √2) / 4 := by
  rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.sin_pi_div_two_sub,
    Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem sin_sq_pi_div_four : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
  rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **The m = 3 table.** `sin²(π d / 8) = s8 (d mod 8)`. -/
theorem sin_sq_pi_mul_div_eight (d : ℤ) :
    Real.sin (Real.pi * (d : ℝ) / 2 ^ 3) ^ 2 = s8 (d % 8) := by
  rw [sin_sq_periodic 3 d]
  have h0 : 0 ≤ d % 8 := Int.emod_nonneg d (by norm_num)
  have h8 : d % 8 < 8 := Int.emod_lt_of_pos d (by norm_num)
  rw [show (2 : ℤ) ^ 3 = 8 by norm_num]
  generalize d % 8 = r at h0 h8 ⊢
  interval_cases r
  · norm_num [s8]
  · rw [show Real.pi * (((1 : ℤ)) : ℝ) / 2 ^ 3 = Real.pi / 8 by push_cast; ring, sin_sq_pi_div_eight]
    norm_num [s8]
  · rw [show Real.pi * (((2 : ℤ)) : ℝ) / 2 ^ 3 = Real.pi / 4 by push_cast; ring, sin_sq_pi_div_four]
    norm_num [s8]
  · rw [show Real.pi * (((3 : ℤ)) : ℝ) / 2 ^ 3 = 3 * Real.pi / 8 by push_cast; ring,
      sin_sq_three_pi_div_eight]
    norm_num [s8]
  · rw [show Real.pi * (((4 : ℤ)) : ℝ) / 2 ^ 3 = Real.pi / 2 by push_cast; ring, Real.sin_pi_div_two]
    norm_num [s8]
  · rw [show Real.pi * (((5 : ℤ)) : ℝ) / 2 ^ 3 = Real.pi - 3 * Real.pi / 8 by push_cast; ring,
      Real.sin_pi_sub, sin_sq_three_pi_div_eight]
    norm_num [s8]
  · rw [show Real.pi * (((6 : ℤ)) : ℝ) / 2 ^ 3 = Real.pi - Real.pi / 4 by push_cast; ring,
      Real.sin_pi_sub, sin_sq_pi_div_four]
    norm_num [s8]
  · rw [show Real.pi * (((7 : ℤ)) : ℝ) / 2 ^ 3 = Real.pi - Real.pi / 8 by push_cast; ring,
      Real.sin_pi_sub, sin_sq_pi_div_eight]
    norm_num [s8]

/-- The part's weight as a real number. -/
noncomputable def pw : ℝ := Real.log 2 / Real.log 3

theorem C_eq_coeff (m : ℕ) (e k kp : ℤ) :
    C m e k kp = coeff ((pw : ℝ) : ℂ) ((1 - pw : ℝ) : ℂ) m e (3 + kp - k).toNat := by
  unfold C Pw pw
  push_cast
  rfl

/-- **Closed form of `|C₃|²`.** With `P = log 2 / log 3`, `Q = 1 - P`, and
`d = gap e (3+kp-k)`: `|C₃|² = 1 - 4PQ·s8(d mod 8)`. -/
theorem normSq_C3 (e k kp : ℤ) :
    normSq (C 3 e k kp) =
      1 - 4 * pw * (1 - pw) * s8 (gap e (3 + kp - k).toNat % 8) := by
  rw [C_eq_coeff, normSq_coeff, sin_sq_pi_mul_div_eight]

/-- The five `|C₃|²` classes, as explicit closed forms. -/
theorem normSq_C3_classes (e k kp : ℤ) :
    let r := gap e (3 + kp - k).toNat % 8
    let N := normSq (C 3 e k kp)
    (r = 0 → N = 1) ∧
    (r = 1 ∨ r = 7 → N = 1 - (2 - √2) * (pw * (1 - pw))) ∧
    (r = 2 ∨ r = 6 → N = 1 - 2 * (pw * (1 - pw))) ∧
    (r = 3 ∨ r = 5 → N = 1 - (2 + √2) * (pw * (1 - pw))) ∧
    (r = 4 → N = (pw - (1 - pw)) ^ 2) := by
  intro r N
  have hN : N = 1 - 4 * pw * (1 - pw) * s8 r := normSq_C3 e k kp
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hN, h]; simp [s8]
  · have h0 : r ≠ 0 := by omega
    rw [hN]; simp only [s8, h0, h, ite_true, ite_false]; ring
  · have h0 : r ≠ 0 := by omega
    have h1 : ¬ (r = 1 ∨ r = 7) := by omega
    rw [hN]; simp only [s8, h0, h1, h, ite_false, ite_true]; ring
  · have h0 : r ≠ 0 := by omega
    have h1 : ¬ (r = 1 ∨ r = 7) := by omega
    have h2 : ¬ (r = 2 ∨ r = 6) := by omega
    rw [hN]; simp only [s8, h0, h1, h2, h, ite_false, ite_true]; ring
  · rw [hN, h]; simp [s8]; ring

/-- **Census of the 64 states** (`e ∈ [0,16)`, `g ∈ {2,3,4,5}`, a full residue system for
`m = 3` by `coeff_congr`): how many states have `gap e g mod 8 ∈ S`. -/
def census (S : List ℤ) : ℕ :=
  ((List.range 16).flatMap fun e => (List.range 4).map fun j => gap (e : ℤ) (j + 2)).countP
    fun d => decide (d % 8 ∈ S)

theorem census_zero : census [0] = 8 := by decide
theorem census_one : census [1, 7] = 16 := by decide
theorem census_two : census [2, 6] = 16 := by decide
theorem census_three : census [3, 5] = 16 := by decide
theorem census_four : census [4] = 8 := by decide

end ModeMagnitudeClosedForm
