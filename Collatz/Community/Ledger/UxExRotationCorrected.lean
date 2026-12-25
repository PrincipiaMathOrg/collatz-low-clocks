import Mathlib

/-!
# Corrected U_x / E_x rotation inequality (lean-4580b0d5b07f)

The delegated statement `D ≥ 0` for `c ≥ 2/3`, `k = h + x`, `g ≥ x`
(note n-7eb820e4dc) is **false as stated**: at `c = 2/3, g = 0, h = 1,
b = 1, x = 0` one gets `D = -4/9` (auditor note n-cc539a7460; the
`c = 2/3` reduction in n-7eb820e4dc has an algebra error).

This file formalizes, with standard axioms only:
* `counterexample` : the exact value `D = -4/9` at that point;
* `D_nonneg_of_one_le_g` : the corrected inequality under the extra
  hypothesis `1 ≤ g` (which excludes exactly the failing `x = g = 0`
  corner, since `g ≥ x`).

No census data; persistence/instantiation are not established here.
-/

namespace UxExRotationCorrected

/-- The delegated difference `D = e(U_x) - e(E_x)` in closed form. -/
noncomputable def D (c : ℝ) (g h b x k : ℕ) : ℝ :=
  c * ((2/3 : ℝ)^x - (2/3 : ℝ)^k) * (2^(g+b+1) - 2)
    - ((c+2)/2) * (2 * (1 - (2/3 : ℝ)^h) * (1 - (2/3 : ℝ)^x)
        + ((2/3 : ℝ)^x - (2/3 : ℝ)^k) * (2^(b+1) - 2))

/-- The delegated statement is false without an extra hypothesis:
at `c = 2/3, g = 0, h = 1, b = 1, x = 0, k = 1`, `D = -4/9 < 0`,
although `c ≥ 2/3`, `k = h + x` and `g ≥ x` all hold. -/
theorem counterexample : D (2/3) 0 1 1 0 1 = -4/9 := by
  unfold D
  norm_num

/-- Key numeric bound: `(2/3)^x * 2^g + (2/3)^x ≥ 2` when `x ≤ g`
and `1 ≤ g`. -/
theorem key_bound {g x : ℕ} (hg : x ≤ g) (hg1 : 1 ≤ g) :
    2 ≤ (2/3 : ℝ)^x * 2^g + (2/3 : ℝ)^x := by
  rcases Nat.lt_or_ge x 3 with hx | hx
  · interval_cases x
    · -- x = 0
      have hG : (2 : ℝ) ≤ 2^g := by
        calc (2 : ℝ) = 2^1 := by norm_num
        _ ≤ 2^g := by exact pow_le_pow_right₀ (by norm_num) hg1
      simp only [pow_zero, one_mul]
      linarith
    · -- x = 1, g ≥ 1
      have hG : (2 : ℝ) ≤ 2^g := by
        calc (2 : ℝ) = 2^1 := by norm_num
        _ ≤ 2^g := by exact pow_le_pow_right₀ (by norm_num) hg1
      norm_num
      linarith [hG]
    · -- x = 2, g ≥ 2
      have hG : (4 : ℝ) ≤ 2^g := by
        calc (4 : ℝ) = 2^2 := by norm_num
        _ ≤ 2^g := by exact pow_le_pow_right₀ (by norm_num) hg
      norm_num
      nlinarith [hG]
  · -- x ≥ 3: (2/3)^x * 2^g = 2^(g-x) * (4/3)^x ≥ (4/3)^3 = 64/27 ≥ 2
    have hsplit : (2/3 : ℝ)^x * 2^g = 2^(g-x) * (4/3 : ℝ)^x := by
      have h1 : (2 : ℝ)^g = 2^x * 2^(g-x) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h1]
      have h2 : (2/3 : ℝ)^x * 2^x = (4/3 : ℝ)^x := by
        rw [← mul_pow]
        norm_num
      calc (2/3 : ℝ)^x * (2^x * 2^(g-x))
          = ((2/3 : ℝ)^x * 2^x) * 2^(g-x) := by ring
        _ = (4/3 : ℝ)^x * 2^(g-x) := by rw [h2]
        _ = 2^(g-x) * (4/3 : ℝ)^x := by ring
    have hge : (64/27 : ℝ) ≤ (2/3 : ℝ)^x * 2^g := by
      rw [hsplit]
      have h3 : (1 : ℝ) ≤ 2^(g-x) := one_le_pow₀ (by norm_num)
      have h4 : (64/27 : ℝ) = (4/3 : ℝ)^3 := by norm_num
      have h5 : (4/3 : ℝ)^3 ≤ (4/3 : ℝ)^x :=
        pow_le_pow_right₀ (by norm_num) hx
      calc (64/27 : ℝ) = (4/3 : ℝ)^3 := h4
        _ ≤ (4/3 : ℝ)^x := h5
        _ = 1 * (4/3 : ℝ)^x := by ring
        _ ≤ 2^(g-x) * (4/3 : ℝ)^x := by
            apply mul_le_mul_of_nonneg_right h3
            positivity
    have hA : (0 : ℝ) ≤ (2/3 : ℝ)^x := by positivity
    linarith

/-- Corrected rotation inequality: `D ≥ 0` under `c ≥ 2/3`,
`k = h + x`, `g ≥ x` and the extra hypothesis `1 ≤ g`. -/
theorem D_nonneg_of_one_le_g {c : ℝ} (hc : 2/3 ≤ c)
    {g h b x k : ℕ} (hk : k = h + x) (hg : x ≤ g) (hg1 : 1 ≤ g) :
    0 ≤ D c g h b x k := by
  set A : ℝ := (2/3 : ℝ)^x with hAdef
  set U : ℝ := (2/3 : ℝ)^h with hUdef
  set G : ℝ := (2 : ℝ)^g with hGdef
  set T : ℝ := (2 : ℝ)^b with hTdef
  have hApos : 0 < A := by positivity
  have hA1 : A ≤ 1 := by
    rw [hAdef]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hU1 : U ≤ 1 := by
    rw [hUdef]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hG2 : 2 ≤ G := by
    rw [hGdef]
    calc (2 : ℝ) = 2^1 := by norm_num
    _ ≤ 2^g := pow_le_pow_right₀ (by norm_num) hg1
  have hT1 : 1 ≤ T := by
    rw [hTdef]
    exact one_le_pow₀ (by norm_num)
  have hkey : 2 ≤ A * G + A := key_bound hg hg1
  -- Factorisation of D.
  have hfact : D c g h b x k
      = (1 - U) * ((c - 2/3) * (A * T * (2*G - 1) - 1)
          + (4/3) * (A * T * (G - 2) + 3*A - 2)) := by
    have hpowk : (2/3 : ℝ)^k = U * A := by
      rw [hk, pow_add, hUdef, hAdef]
    have hpowgb : (2 : ℝ)^(g+b+1) = 2 * G * T := by
      rw [hGdef, hTdef, pow_add, pow_add]
      ring
    have hpowb : (2 : ℝ)^(b+1) = 2 * T := by
      rw [hTdef, pow_add]
      ring
    unfold D
    rw [hpowk, hpowgb, hpowb]
    ring
  rw [hfact]
  apply mul_nonneg (by linarith : (0:ℝ) ≤ 1 - U)
  -- Coefficient bracket ≥ 0.
  have hcoeff : 0 ≤ A * T * (2*G - 1) - 1 := by
    have h1 : A * (2*G - 1) ≤ A * T * (2*G - 1) := by
      have hpos : 0 ≤ A * (2*G - 1) := by
        apply mul_nonneg hApos.le
        linarith
      calc A * (2*G - 1) = 1 * (A * (2*G - 1)) := by ring
        _ ≤ T * (A * (2*G - 1)) :=
            mul_le_mul_of_nonneg_right hT1 hpos
        _ = A * T * (2*G - 1) := by ring
    have h2 : 1 ≤ A * (2*G - 1) := by
      -- A*(2G-1) = (A*G + A) + A*(G-2) ≥ 2 + 0
      have h3 : 0 ≤ A * (G - 2) := mul_nonneg hApos.le (by linarith)
      nlinarith [hkey, h3]
    linarith
  -- Constant bracket ≥ 0.
  have hbrack : 0 ≤ A * T * (G - 2) + 3*A - 2 := by
    have h1 : A * (G - 2) ≤ A * T * (G - 2) := by
      have hpos : 0 ≤ A * (G - 2) := mul_nonneg hApos.le (by linarith)
      calc A * (G - 2) = 1 * (A * (G - 2)) := by ring
        _ ≤ T * (A * (G - 2)) := mul_le_mul_of_nonneg_right hT1 hpos
        _ = A * T * (G - 2) := by ring
    nlinarith [hkey, h1]
  have hc' : 0 ≤ c - 2/3 := by linarith
  exact add_nonneg (mul_nonneg hc' hcoeff)
    (mul_nonneg (by norm_num) hbrack)

end UxExRotationCorrected

#print axioms UxExRotationCorrected.counterexample
#print axioms UxExRotationCorrected.key_bound
#print axioms UxExRotationCorrected.D_nonneg_of_one_le_g
