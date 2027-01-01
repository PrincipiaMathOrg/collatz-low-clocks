import Mathlib

/-!
Abstract E-frontier gradient ratio and two-sided regret separability
(thinking-g slices 183-184, freeze v28).  Abstract reals only: no census
identification and no persistence is established here.
-/

namespace EFrontierGradientRegret

/-- The abstract frontier function. -/
noncomputable def E (a b : ℝ) : ℝ := (10 + 10 * a) / (1 - b)

/-- The cap deficit `D(T) = 10*a0 + 10 + T*(b0-1)`. -/
noncomputable def Dcap (a0 b0 T : ℝ) : ℝ := 10 * a0 + 10 + T * (b0 - 1)

/-- Two-sided separable regret. -/
noncomputable def regret2 (x y c d : ℝ) : ℝ := max 0 (y - d) + max 0 (x - c)

theorem increment_b {a b h : ℝ} (hb : b ≠ 1) (hbh : b + h ≠ 1) :
    E a (b + h) - E a b = h * E a b / (1 - b - h) := by
  have h1 : (1 : ℝ) - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  have h2 : (1 : ℝ) - b - h ≠ 0 := by
    intro hc; apply hbh; linarith
  have h3 : (1 : ℝ) - (b + h) ≠ 0 := by
    intro hc; apply hbh; linarith
  unfold E
  field_simp
  ring

theorem increment_a {a b h : ℝ} (hb : b ≠ 1) :
    E (a + h) b - E a b = 10 * h / (1 - b) := by
  unfold E
  field_simp
  ring

/-- Derivative in the `b` direction. -/
theorem hasDerivAt_b {a b : ℝ} (hb : b ≠ 1) :
    HasDerivAt (fun t => E a t) (E a b / (1 - b)) b := by
  have h1 : (1 : ℝ) - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  have hden : HasDerivAt (fun t : ℝ => (1 - t)⁻¹) ((1 - b) ^ 2)⁻¹ b := by
    have h := ((hasDerivAt_const b (1 : ℝ)).sub (hasDerivAt_id b)).inv h1
    convert h using 1
    · ext t
      simp [Pi.inv_apply, Pi.sub_apply]
    · simp [Pi.sub_apply]
  have h := hden.const_mul (10 + 10 * a)
  convert h using 1
  · ext t
    unfold E
    rw [div_eq_mul_inv]
  · unfold E
    field_simp

/-- Derivative in the `a` direction. -/
theorem hasDerivAt_a {a b : ℝ} (hb : b ≠ 1) :
    HasDerivAt (fun t => E t b) (10 / (1 - b)) a := by
  have h1 : (1 : ℝ) - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  have h := ((hasDerivAt_const a (10 : ℝ)).add
    ((hasDerivAt_const a (10 : ℝ)).mul (hasDerivAt_id a))).div_const (1 - b)
  convert h using 1
  · ext t
    rfl
  · field_simp
    ring

/-- The gradient ratio is exactly `E / 10`. -/
theorem gradient_ratio {a b : ℝ} (hb : b ≠ 1) :
    (E a b / (1 - b)) / (10 / (1 - b)) = E a b / 10 := by
  have h1 : (1 : ℝ) - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  field_simp

/-- Exact finite-difference comparison: per unit `db` increment exceeds
`(T/10)` times the per unit `da` increment iff `E*(1-b) > T*(1-b-h)`
(for positive denominators).  As `h → 0` this is the `E > T` threshold. -/
theorem increment_compare_iff {a b h T : ℝ} (hb : b < 1) (hbh : b + h < 1)
    (hh : 0 < h) :
    (T / 10) * ((E (a + h) b - E a b) / h) < (E a (b + h) - E a b) / h ↔
      T * (1 - b - h) < E a b * (1 - b) := by
  have h1 : (0 : ℝ) < 1 - b := by linarith
  have h2 : (0 : ℝ) < 1 - b - h := by linarith
  rw [increment_a (ne_of_lt hb), increment_b (ne_of_lt hb) (ne_of_lt hbh)]
  have e1 : (10 * h / (1 - b)) / h = 10 / (1 - b) := by
    field_simp
  have e2 : (h * E a b / (1 - b - h)) / h = E a b / (1 - b - h) := by
    field_simp
  rw [e1, e2]
  have e3 : T / 10 * (10 / (1 - b)) = T / (1 - b) := by
    field_simp
  rw [e3]
  constructor
  · intro hlt
    have h' := (div_lt_iff₀ h1).mp hlt
    rw [div_mul_eq_mul_div, lt_div_iff₀ h2] at h'
    exact h'
  · intro hlt
    apply (div_lt_iff₀ h1).mpr
    rw [div_mul_eq_mul_div, lt_div_iff₀ h2]
    exact hlt

theorem regret2_nonneg (x y c d : ℝ) : 0 ≤ regret2 x y c d := by
  unfold regret2
  positivity

theorem regret2_eq_zero_iff {x y c d : ℝ} :
    regret2 x y c d = 0 ↔ y ≤ d ∧ x ≤ c := by
  unfold regret2
  constructor
  · intro h
    have h1 : max 0 (y - d) = 0 := by
      have := le_max_left (0 : ℝ) (y - d)
      have := le_max_left (0 : ℝ) (x - c)
      linarith [le_max_left (0 : ℝ) (y - d), le_max_left (0 : ℝ) (x - c)]
    have h2 : max 0 (x - c) = 0 := by
      linarith [le_max_left (0 : ℝ) (y - d), le_max_left (0 : ℝ) (x - c)]
    constructor <;> linarith [le_max_right (0 : ℝ) (y - d),
      le_max_right (0 : ℝ) (x - c)]
  · rintro ⟨h1, h2⟩
    rw [max_eq_left (by linarith : y - d ≤ 0), max_eq_left (by linarith : x - c ≤ 0)]
    norm_num

/-- Cap feasibility: shifting `a` down by `c` and `b` down by `d` brings
`E` at or below `T` iff `10*c + T*d ≥ D(T)` (corrected: the delegated `10*d + T*c` swaps the shifts). -/
theorem cap_feasible_iff {a0 b0 c d T : ℝ} (hb : b0 - d < 1) :
    E (a0 - c) (b0 - d) ≤ T ↔ Dcap a0 b0 T ≤ 10 * c + T * d := by
  have h1 : (0 : ℝ) < 1 - (b0 - d) := by linarith
  unfold E Dcap
  rw [div_le_iff₀ h1]
  constructor <;> intro h <;> linarith

/-- Exact instance, `E` value. -/
theorem instance_E :
    E (637784 / 1000000) (288366 / 1000000) = 16377840 / 711634 := by
  unfold E
  norm_num

/-- Exact instance, gradient ratio. -/
theorem instance_ratio :
    E (637784 / 1000000) (288366 / 1000000) / 10 = 1637784 / 711634 := by
  rw [instance_E]
  norm_num

/-- Exact instance, `D(20)`. -/
theorem instance_D20 :
    Dcap (637784 / 1000000) (288366 / 1000000) 20 = 214516 / 100000 := by
  unfold Dcap
  norm_num

#print axioms increment_b
#print axioms gradient_ratio
#print axioms increment_compare_iff
#print axioms cap_feasible_iff
#print axioms instance_E

end EFrontierGradientRegret
