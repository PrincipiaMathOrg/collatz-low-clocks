import Mathlib

/-!
# Dyadic cosine partial products (lean-e134a9dbe3a6, the `cos` identity)

`sin x · ∏_{j<L} 2cos(2^j x) = sin(2^L x)`, hence
`∏_{j<L} |cos(π 2^(i+j)/M)| · |sin(π 2^i/M)| = 2^(-L) |sin(π 2^(i+L)/M)|`.
-/

namespace CollatzConjecture.CosDyadicProduct


open Finset

theorem sin_mul_prod (x : ℝ) : ∀ L : ℕ,
    Real.sin x * ∏ j ∈ range L, (2 * Real.cos (2 ^ j * x)) = Real.sin (2 ^ L * x)
  | 0 => by simp
  | L + 1 => by
    rw [prod_range_succ, ← mul_assoc, sin_mul_prod x L, pow_succ]
    have : (2 : ℝ) ^ L * 2 * x = 2 * (2 ^ L * x) := by ring
    rw [this, Real.sin_two_mul]; ring

theorem abs_prod_cos (x : ℝ) (L : ℕ) :
    |Real.sin x| * ∏ j ∈ range L, |Real.cos (2 ^ j * x)| = |Real.sin (2 ^ L * x)| / 2 ^ L := by
  have h := congrArg abs (sin_mul_prod x L)
  rw [abs_mul, abs_prod] at h
  simp only [abs_mul, abs_two, prod_mul_distrib, prod_const, card_range] at h
  rw [eq_div_iff (by positivity), ← h]; ring

/-- The identity in the form of the part: `x = π 2^i / M`. -/
theorem prod_abs_cos_eq {M : ℝ} (i L : ℕ) (hs : Real.sin (Real.pi * 2 ^ i / M) ≠ 0) :
    ∏ j ∈ range L, |Real.cos (Real.pi * 2 ^ (i + j) / M)| =
      |Real.sin (Real.pi * 2 ^ (i + L) / M)| / (2 ^ L * |Real.sin (Real.pi * 2 ^ i / M)|) := by
  have key := abs_prod_cos (Real.pi * 2 ^ i / M) L
  have e : ∀ n : ℕ, Real.pi * 2 ^ (i + n) / M = 2 ^ n * (Real.pi * 2 ^ i / M) := by
    intro n; rw [pow_add]; ring
  simp only [e]
  have hpos : 0 < |Real.sin (Real.pi * 2 ^ i / M)| := abs_pos.2 hs
  generalize |Real.sin (Real.pi * 2 ^ i / M)| = s at key hpos ⊢
  generalize ∏ j ∈ range L, |Real.cos (2 ^ j * (Real.pi * 2 ^ i / M))| = P at key ⊢
  generalize |Real.sin (2 ^ L * (Real.pi * 2 ^ i / M))| = S at key ⊢
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  rw [eq_div_iff (by positivity)]
  rw [eq_div_iff h2.ne'] at key
  linear_combination key

end CollatzConjecture.CosDyadicProduct
