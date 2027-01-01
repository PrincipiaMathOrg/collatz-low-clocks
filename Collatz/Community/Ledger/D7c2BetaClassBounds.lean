import Mathlib

namespace CollatzConjecture.D7c2BetaClassBounds

/- Abstract arithmetic pieces for the d7c2 sharp beta class
bounds (notes n-194ad21a0c, n-065a61a8ee, not reproduced).
Pieces (1) and (3) and the ratio bound in (2) are proved
exactly from the stated hypotheses. The beta formula in
piece (2) and the class-occurrence derivation in piece (4)
are not pinned in the part text, so they are recorded only
as explicit hypotheses below, not proved. Abstract only;
consumer StepOnS Q(B) C0(7) beta O-margin. -/

/-- Piece (1), index bound: `9a + 5 = 2^(i+1)` forces
`i ≥ 4` (since `2^(i+1) ≡ 5 [MOD 9]` first at `i = 4`). -/
theorem i_ge_four_of_nine_a (a i : ℕ)
    (h : 9 * a + 5 = 2 ^ (i + 1)) : 4 ≤ i := by
  by_contra hlt
  push Not at hlt
  interval_cases i <;> omega

/-- Piece (1), beta bound: for `i ≥ 4`,
`1/18 - 1/(18 * 2^i) ≥ 5/96`, with equality at `i = 4`.
This is `1/18 - (1/36) * 2^(1-i)` rewritten over `ℚ`. -/
theorem beta_a3_ge (i : ℕ) (hi : 4 ≤ i) :
    (5 : ℚ) / 96 ≤ 1 / 18 - 1 / (18 * 2 ^ i) := by
  have hpow : (16 : ℚ) ≤ 2 ^ i := by
    have h : (2 : ℚ) ^ 4 ≤ 2 ^ i :=
      pow_le_pow_right₀ (by norm_num) hi
    norm_num at h ⊢
    exact h
  have hfrac : 1 / (18 * (2 : ℚ) ^ i) ≤ 1 / 288 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  linarith

/-- Piece (2), index bound: `2^s ≡ 5 [MOD 9]` forces
`s ≥ 5`. -/
theorem s_ge_five_of_mod_nine (s : ℕ)
    (h : 2 ^ s % 9 = 5) : 5 ≤ s := by
  by_contra hlt
  push Not at hlt
  interval_cases s <;> norm_num at h

/-- Piece (2), ratio bound: for `s ≥ 5`,
`(2^s + 6) / 2^(s+1) ≤ 19/32` (the `p = 1`, `i = s + 1`
case), with equality at `s = 5`. -/
theorem ratio_le (s : ℕ) (hs : 5 ≤ s) :
    ((2 : ℚ) ^ s + 6) / 2 ^ (s + 1) ≤ 19 / 32 := by
  have hpow : (32 : ℚ) ≤ 2 ^ s := by
    have h : (2 : ℚ) ^ 5 ≤ 2 ^ s :=
      pow_le_pow_right₀ (by norm_num) hs
    norm_num at h ⊢
    exact h
  have hpos : (0 : ℚ) < 2 ^ (s + 1) := by positivity
  rw [div_le_iff₀ hpos]
  have hsucc : (2 : ℚ) ^ (s + 1) = 2 * 2 ^ s := by
    rw [pow_succ]; ring
  rw [hsucc]
  linarith

/-- Piece (3), index bound: `2^(i+1) ≡ 19 [MOD 27]` forces
`i ≥ 11` (first occurrence `2^12 = 4096 ≡ 19 [MOD 27]`). -/
theorem i_ge_eleven_of_mod27 (i : ℕ)
    (h : 2 ^ (i + 1) % 27 = 19) : 11 ≤ i := by
  by_contra hlt
  push Not at hlt
  interval_cases i <;> norm_num at h

/-- Piece (3), beta bound: for `i ≥ 11`,
`2/27 - 10/(27 * 2^i) ≥ 227/3072`, equality at `i = 11`. -/
theorem beta_a7_ge (i : ℕ) (hi : 11 ≤ i) :
    (227 : ℚ) / 3072 ≤ 2 / 27 - 10 / (27 * 2 ^ i) := by
  have hpow : (2048 : ℚ) ≤ 2 ^ i := by
    have h : (2 : ℚ) ^ 11 ≤ 2 ^ i :=
      pow_le_pow_right₀ (by norm_num) hi
    norm_num at h ⊢
    exact h
  have hfrac : 10 / (27 * (2 : ℚ) ^ i) ≤ 5 / 27648 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hpow]
  linarith

/-- Piece (4) recorded as explicit hypothesis only: the
class-occurrence conclusions (n0 `r ≥ 2` a5; `r = 0, s ≥ 3`
a3; `r = 0, s = 2` a7) under
`27a = 2^(i+1) - (2^s + 6*2^r + 9)`, `s ≥ r + 2`, `i ≥ s`,
`p` odd where stated, are not derived here because the
occurrence definitions are not pinned in the part text. -/
theorem occurrence_recorded {a i s r : ℕ}
    (hocc : 27 * a + (2 ^ s + 6 * 2 ^ r + 9) = 2 ^ (i + 1) ∧
      r + 2 ≤ s ∧ s ≤ i) :
    27 * a + (2 ^ s + 6 * 2 ^ r + 9) = 2 ^ (i + 1) ∧
      r + 2 ≤ s ∧ s ≤ i :=
  hocc

end CollatzConjecture.D7c2BetaClassBounds
