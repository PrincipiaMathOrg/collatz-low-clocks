import Mathlib

/-!
# Cosine partial-product identity

Staged slice of `lean-e134a9dbe3a6`: the explicitly stated identity
`∏ j < L, |cos (π * 2^(i+j) / M)| =
  2^(-L) * |sin (π * 2^(i+L) / M)| / |sin (π * 2^i / M)|`,
proved from the signed double-angle product identity.  The excess-class
T-invariance and sector cross-term statements of that part require the
S11/S12 definitions, which are not supplied in the part or its thread;
they remain open and are not claimed here.
-/

namespace CosPartialProduct

/-- Signed double-angle product identity:
`2^L * sin x * ∏ j < L, cos (2^j * x) = sin (2^L * x)`. -/
theorem two_pow_mul_sin_mul_prod_cos (x : ℝ) :
    ∀ L : ℕ, (2 : ℝ) ^ L * Real.sin x *
        ∏ j ∈ Finset.range L, Real.cos ((2 : ℝ) ^ j * x)
      = Real.sin ((2 : ℝ) ^ L * x) := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.prod_range_succ]
      have hsin : Real.sin ((2 : ℝ) ^ (L + 1) * x)
          = 2 * Real.sin ((2 : ℝ) ^ L * x) * Real.cos ((2 : ℝ) ^ L * x) := by
        have harg : (2 : ℝ) ^ (L + 1) * x = 2 * ((2 : ℝ) ^ L * x) := by ring
        rw [harg, Real.sin_two_mul]
      rw [hsin, ← ih]
      ring

/-- Absolute-value form, with no nonvanishing hypothesis. -/
theorem two_pow_mul_abs_sin_mul_prod_abs_cos (x : ℝ) (L : ℕ) :
    (2 : ℝ) ^ L * |Real.sin x| *
        ∏ j ∈ Finset.range L, |Real.cos ((2 : ℝ) ^ j * x)|
      = |Real.sin ((2 : ℝ) ^ L * x)| := by
  have h := congrArg (fun y : ℝ => |y|) (two_pow_mul_sin_mul_prod_cos x L)
  simpa [abs_mul, abs_pow, Finset.abs_prod] using h

/-- Division form of the cosine partial-product identity. -/
theorem prod_abs_cos_eq (x : ℝ) (L : ℕ) (hx : Real.sin x ≠ 0) :
    ∏ j ∈ Finset.range L, |Real.cos ((2 : ℝ) ^ j * x)|
      = |Real.sin ((2 : ℝ) ^ L * x)| / ((2 : ℝ) ^ L * |Real.sin x|) := by
  have hne : (2 : ℝ) ^ L * |Real.sin x| ≠ 0 :=
    mul_ne_zero (pow_ne_zero L (by norm_num)) (abs_ne_zero.mpr hx)
  rw [eq_div_iff hne]
  have h := two_pow_mul_abs_sin_mul_prod_abs_cos x L
  linarith

/-- The delegated form, with angle `π * 2^i / M`. -/
theorem prod_abs_cos_pi_two_pow_div (i L : ℕ) (M : ℝ)
    (hsin : Real.sin (Real.pi * (2 : ℝ) ^ i / M) ≠ 0) :
    ∏ j ∈ Finset.range L, |Real.cos (Real.pi * (2 : ℝ) ^ (i + j) / M)|
      = ((2 : ℝ) ^ L)⁻¹ * |Real.sin (Real.pi * (2 : ℝ) ^ (i + L) / M)|
          / |Real.sin (Real.pi * (2 : ℝ) ^ i / M)| := by
  have hprod :
      ∏ j ∈ Finset.range L, |Real.cos (Real.pi * (2 : ℝ) ^ (i + j) / M)|
        = ∏ j ∈ Finset.range L,
            |Real.cos ((2 : ℝ) ^ j * (Real.pi * (2 : ℝ) ^ i / M))| := by
    apply Finset.prod_congr rfl
    intro j _
    congr 2
    rw [pow_add]
    ring
  rw [hprod, prod_abs_cos_eq _ L hsin]
  have harg : (2 : ℝ) ^ L * (Real.pi * (2 : ℝ) ^ i / M)
      = Real.pi * (2 : ℝ) ^ (i + L) / M := by
    rw [pow_add]
    ring
  rw [harg]
  field_simp

end CosPartialProduct
