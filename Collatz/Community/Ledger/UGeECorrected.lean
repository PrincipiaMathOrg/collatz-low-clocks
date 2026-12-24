import Mathlib

/-!
# Corrected U ≥ E arithmetic (D ≥ 0)

Abstract exact arithmetic for the Q(B)/ChartAsk exact L0 consumer:
with `c ≥ 2/3`, naturals `g h b x k`, `k = h + x`, `x ≤ g` and
`1 ≤ g + x`, the quantity

`D = c*(u_x-u_k)*(2^(g+b+1)-2)
     - ((c+2)/2)*(2*(1-u_h)*(1-u_x)+(u_x-u_k)*(2^(b+1)-2))`,
`u_i = (2/3)^i`,

is nonnegative. The hypothesis `1 ≤ g + x` is essential: without it
`g = x = 0`, `h = b = 1`, `c = 2/3` gives `D = -4/9`
(`counterexample_without_gx` below), so only the corrected form is
formalized. No census or persistence claim is made here.
-/

namespace CollatzConjecture.UGeECorrected

/-- The false form without `1 ≤ g + x`: at `g = x = 0`, `h = b = 1`,
`c = 2/3` the quantity equals `-4/9 < 0`. -/
theorem counterexample_without_gx :
    (2/3 : ℝ) * ((2/3 : ℝ)^0 - (2/3 : ℝ)^1) * (2^(0+1+1) - 2)
      - (((2/3 : ℝ)+2)/2)
        * (2 * (1 - (2/3 : ℝ)^1) * (1 - (2/3 : ℝ)^0)
           + ((2/3 : ℝ)^0 - (2/3 : ℝ)^1) * (2^(1+1) - 2))
      = -4/9 := by
  norm_num

/-- Corrected U ≥ E: `D ≥ 0` under `2/3 ≤ c`, `k = h + x`, `x ≤ g`,
`1 ≤ g + x`. -/
theorem d_nonneg {c : ℝ} {g h b x k : ℕ}
    (hc : 2/3 ≤ c) (hk : k = h + x) (hgx : x ≤ g) (hg1 : 1 ≤ g + x) :
    0 ≤ c * ((2/3 : ℝ)^x - (2/3 : ℝ)^k) * (2^(g+b+1) - 2)
      - ((c+2)/2)
        * (2 * (1 - (2/3 : ℝ)^h) * (1 - (2/3 : ℝ)^x)
           + ((2/3 : ℝ)^x - (2/3 : ℝ)^k) * (2^(b+1) - 2)) := by
  -- abbreviations
  set u : ℝ := (2/3 : ℝ)^x with hu
  set uh : ℝ := (2/3 : ℝ)^h with huh
  set A : ℝ := (2 : ℝ)^(b+1) with hA
  set G : ℝ := (2 : ℝ)^(g+b+1) with hG
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 1 := by
    rw [hu]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have huh_pos : 0 < uh := by positivity
  have huh_le : uh ≤ 1 := by
    rw [huh]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hA2 : 2 ≤ A := by
    rw [hA]
    calc (2 : ℝ) = 2^1 := by norm_num
    _ ≤ 2^(b+1) := by
        apply pow_le_pow_right₀ (by norm_num)
        omega
  have hG_eq : G = (2 : ℝ)^g * A := by
    rw [hG, hA, ← pow_add, show g + b + 1 = g + (b + 1) from by omega]
  have hg_pos : 1 ≤ g := by
    by_contra hg
    push Not at hg
    interval_cases g
    simp at hgx
    omega
  -- u * 2^g ≥ 1, since 2^g ≥ 2^x and u * 2^x = (4/3)^x ≥ 1
  have h2g : (2 : ℝ)^x ≤ (2 : ℝ)^g :=
    pow_le_pow_right₀ (by norm_num) hgx
  have hu2x : u * (2 : ℝ)^x = (4/3 : ℝ)^x := by
    rw [hu, ← mul_pow]
    norm_num
  have hu2g : 1 ≤ u * (2 : ℝ)^g := by
    have h1 : (1 : ℝ) ≤ (4/3 : ℝ)^x :=
      one_le_pow₀ (by norm_num)
    have h2 : u * (2 : ℝ)^x ≤ u * (2 : ℝ)^g :=
      mul_le_mul_of_nonneg_left h2g hu_pos.le
    rw [hu2x] at h2
    linarith
  -- u ≥ (2/3)^g since x ≤ g
  have hu_ge : (2/3 : ℝ)^g ≤ u := by
    rw [hu]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hgx
  -- key bound: u * (G - 2*A + 6) ≥ 4
  have hkey : 4 ≤ u * (G - 2 * A + 6) := by
    rw [hG_eq]
    rcases eq_or_lt_of_le hg_pos with hg | hg
    · -- g = 1: G = 2A, expression is 6u, and x ≤ 1 gives u ≥ 2/3
      have hg1' : g = 1 := hg.symm
      subst hg1'
      have hu23 : (2/3 : ℝ) ≤ u := by
        have := hu_ge
        norm_num at this ⊢
        exact this
      have h2g1 : (2 : ℝ)^(1 : ℕ) = 2 := by norm_num
      rw [h2g1]
      nlinarith [hu23, hu_pos]
    · -- g ≥ 2
      have h2g2 : (4 : ℝ) ≤ (2 : ℝ)^g := by
        calc (4 : ℝ) = 2^2 := by norm_num
        _ ≤ 2^g := pow_le_pow_right₀ (by norm_num) hg
      have hfactor : 2 * (2 : ℝ)^g + 2 ≤ (2 : ℝ)^g * A - 2 * A + 6 := by
        nlinarith [hA2, h2g2, mul_le_mul_of_nonneg_right
          (show (0 : ℝ) ≤ (2 : ℝ)^g - 2 by linarith)
          (show (0 : ℝ) ≤ A - 2 by linarith)]
      have hstep : u * (2 * (2 : ℝ)^g + 2) ≤ u * ((2 : ℝ)^g * A - 2 * A + 6) :=
        mul_le_mul_of_nonneg_left hfactor hu_pos.le
      suffices h : 4 ≤ u * (2 * (2 : ℝ)^g + 2) by linarith
      rcases eq_or_lt_of_le (show 2 ≤ g from hg) with hg2 | hg3
      · -- g = 2: u ≥ 4/9, expression is 10u
        have hg2' : g = 2 := hg2.symm
        subst hg2'
        have hu49 : (4/9 : ℝ) ≤ u := by
          have := hu_ge
          norm_num at this ⊢
          exact this
        norm_num
        linarith
      · -- g ≥ 3: u * 2^g ≥ (4/3)^g ≥ 64/27
        have h43 : (64/27 : ℝ) ≤ (4/3 : ℝ)^g := by
          calc (64/27 : ℝ) = (4/3 : ℝ)^3 := by norm_num
          _ ≤ (4/3 : ℝ)^g := pow_le_pow_right₀ (by norm_num) hg3
        have hu2g' : (4/3 : ℝ)^g ≤ u * (2 : ℝ)^g := by
          have h := mul_le_mul_of_nonneg_right hu_ge
            (show (0 : ℝ) ≤ (2 : ℝ)^g by positivity)
          rw [← mul_pow] at h
          norm_num at h ⊢
          exact h
        nlinarith [hu_pos, h43, hu2g']
  -- coefficient of c in I(c) is nonnegative
  have hcoeff : 0 ≤ u * G - u * A / 2 - 1 := by
    rw [hG_eq]
    have hbracket : (1/2 : ℝ) ≤ u * (2 : ℝ)^g - u / 2 := by linarith [hu2g, hu_le]
    have hprod : (1 : ℝ) ≤ A * (u * (2 : ℝ)^g - u / 2) := by
      calc (1 : ℝ) = 2 * (1/2) := by norm_num
      _ ≤ A * (u * (2 : ℝ)^g - u / 2) :=
          mul_le_mul hA2 hbracket (by norm_num) (by linarith)
    nlinarith [hprod]
  -- factor D = (1 - uh) * I(c), I(c) = I(2/3) + (c - 2/3) * coeff
  have huk : (2/3 : ℝ)^k = u * uh := by
    rw [hk, pow_add, hu, huh]
    ring
  have hI : 0 ≤ c * u * (G - 2) - (c + 2) * (1 - u)
      - ((c + 2) / 2) * u * (A - 2) := by
    have hdecomp : c * u * (G - 2) - (c + 2) * (1 - u)
        - ((c + 2) / 2) * u * (A - 2)
        = (2/3) * (u * (G - 2 * A + 6) - 4)
          + (c - 2/3) * (u * G - u * A / 2 - 1) := by
      ring
    rw [hdecomp]
    have h1 : 0 ≤ (2/3 : ℝ) * (u * (G - 2 * A + 6) - 4) := by
      apply mul_nonneg (by norm_num)
      linarith [hkey]
    have h2 : 0 ≤ (c - 2/3) * (u * G - u * A / 2 - 1) :=
      mul_nonneg (by linarith) hcoeff
    linarith
  have hD : c * ((2/3 : ℝ)^x - (2/3 : ℝ)^k) * (2^(g+b+1) - 2)
      - ((c+2)/2)
        * (2 * (1 - (2/3 : ℝ)^h) * (1 - (2/3 : ℝ)^x)
           + ((2/3 : ℝ)^x - (2/3 : ℝ)^k) * (2^(b+1) - 2))
      = (1 - uh) * (c * u * (G - 2) - (c + 2) * (1 - u)
          - ((c + 2) / 2) * u * (A - 2)) := by
    rw [huk]
    simp only [hu, huh, hA, hG]
    ring
  rw [hD]
  exact mul_nonneg (by linarith [huh_le]) hI

#print axioms counterexample_without_gx
#print axioms d_nonneg

end CollatzConjecture.UGeECorrected
