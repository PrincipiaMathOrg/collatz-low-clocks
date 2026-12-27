import Mathlib

/-!
Abstract core of the pointwise arbitrary-centre reduction (note n-f3b8f89f73).

Explicit-hypothesis form only: affine-label instantiation for the seven shells,
the prime-factorisation clock classification, equation classification for
general `s`, transient constants and exotic-cycle exclusion are NOT proved here.

Correction to the delegated constant: `5.2842 - log2 3 = 3.699237... < 3.6993`,
so the excess threshold formalised below is `3.6992`, not `3.6993`.
-/

namespace ArbitraryCentreReduction

/-- Slopes with a common denominator `D` are either equal or `1 / D` apart. -/
theorem slope_gap (p q : ℤ) (D : ℕ) (hD : 0 < D) (h : p ≠ q) :
    1 / (D : ℚ) ≤ |(p : ℚ) / D - (q : ℚ) / D| := by
  have hne : p - q ≠ 0 := sub_ne_zero.mpr h
  have hpos : 0 < |p - q| := abs_pos.mpr hne
  have h1 : 1 ≤ |p - q| := hpos
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hcast : (1 : ℚ) ≤ |(p : ℚ) - q| := by
    have hcast' : (1 : ℚ) ≤ |((p - q : ℤ) : ℚ)| := by exact_mod_cast h1
    push_cast at hcast'
    exact hcast'
  rw [← sub_div, abs_div]
  have habsD : |(D : ℚ)| = D := abs_of_pos hDq
  rw [habsD]
  rw [div_le_div_iff_of_pos_right hDq]
  calc (1 : ℚ) ≤ |(p : ℚ) - q| := hcast
    _ = |(p : ℚ) - q| := rfl

/-- Contact at a large address `U` forces equal slopes: unequal slopes with
common denominator `D` would move the value by more than the intercept bounds. -/
theorem contact_slope_eq (p q : ℤ) (D : ℕ) (hD : 0 < D)
    (U beta beta' B1 B2 : ℚ) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hbeta : |beta| ≤ B1) (hbeta' : |beta'| ≤ B2)
    (hU : (D : ℚ) * (B1 + B2) < U)
    (hcontact : (p : ℚ) / D * U + beta = (q : ℚ) / D * U + beta') :
    p = q := by
  by_contra hne
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hUpos : 0 < U := lt_of_le_of_lt (mul_nonneg hDq.le (add_nonneg hB1 hB2)) hU
  have hgap := slope_gap p q D hD hne
  have hmove : |((p : ℚ) / D - (q : ℚ) / D) * U| ≤ B1 + B2 := by
    have heq : ((p : ℚ) / D - (q : ℚ) / D) * U = beta' - beta := by
      linear_combination hcontact
    rw [heq]
    calc |beta' - beta| ≤ |beta'| + |beta| := abs_sub beta' beta
      _ ≤ B2 + B1 := add_le_add hbeta' hbeta
      _ = B1 + B2 := add_comm B2 B1
  have hlower : U / D ≤ |((p : ℚ) / D - (q : ℚ) / D) * U| := by
    rw [abs_mul, abs_of_pos hUpos]
    have := mul_le_mul_of_nonneg_right hgap hUpos.le
    calc U / D = 1 / D * U := by ring
      _ ≤ |(p : ℚ) / D - (q : ℚ) / D| * U := this
  have hlt : B1 + B2 < U / D := by
    rw [lt_div_iff₀ hDq]
    calc (B1 + B2) * D = D * (B1 + B2) := by ring
      _ < U := hU
  exact absurd (le_trans hlower hmove) (not_le.mpr hlt)

/-- The exceptional equation is exactly the receiver-value equation at the
release address, rearranged. -/
theorem exceptional_eq_of_receiver (beta cp A : ℤ) (op os s : ℕ)
    (h : (3 : ℤ) ^ op * beta + cp + (3 : ℤ) ^ os * A = -((2 : ℤ) ^ s)) :
    -beta * (3 : ℤ) ^ op = (2 : ℤ) ^ s + cp + (3 : ℤ) ^ os * A := by
  linear_combination -h

theorem receiver_of_exceptional_eq (beta cp A : ℤ) (op os s : ℕ)
    (h : -beta * (3 : ℤ) ^ op = (2 : ℤ) ^ s + cp + (3 : ℤ) ^ os * A) :
    (3 : ℤ) ^ op * beta + cp + (3 : ℤ) ^ os * A = -((2 : ℤ) ^ s) := by
  linear_combination -h

/-- Sign corollary: an exceptional-equation solution has `beta < 0`
(so a centre with `beta ≥ 0`, in particular the `y ≥ 0` case under the
explicit sign hypothesis on its signed orbit, cannot contact this way). -/
theorem beta_neg_of_exceptional (beta cp A : ℤ) (op os s : ℕ)
    (hcp : 0 ≤ cp) (hA : 0 < A)
    (h : -beta * (3 : ℤ) ^ op = (2 : ℤ) ^ s + cp + (3 : ℤ) ^ os * A) :
    beta < 0 := by
  have hpow : (0 : ℤ) < (3 : ℤ) ^ op := pow_pos (by norm_num) op
  have hrhs : (0 : ℤ) < (2 : ℤ) ^ s + cp + (3 : ℤ) ^ os * A := by
    have h1 : (0 : ℤ) < (2 : ℤ) ^ s := pow_pos (by norm_num) s
    have h2 : (0 : ℤ) < (3 : ℤ) ^ os * A :=
      mul_pos (pow_pos (by norm_num) os) hA
    linarith
  have hpos : (0 : ℤ) < -beta * (3 : ℤ) ^ op := h.symm ▸ hrhs
  by_contra hge
  push Not at hge
  have hnonpos : -beta * (3 : ℤ) ^ op ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hge) hpow.le
  linarith

theorem no_exceptional_of_nonneg (beta cp A : ℤ) (op os s : ℕ)
    (hbeta : 0 ≤ beta) (hcp : 0 ≤ cp) (hA : 0 < A)
    (h : -beta * (3 : ℤ) ^ op = (2 : ℤ) ^ s + cp + (3 : ℤ) ^ os * A) :
    False :=
  absurd (beta_neg_of_exceptional beta cp A op os s hcp hA h) (not_lt.mpr hbeta)

/-- `beta = -1` never solves the exceptional equation when `A ≥ 3`,
`o_s ≥ s - 1`, `o' ≤ s` and `2 ^ s + c' > 0`. -/
theorem beta_ne_neg_one (cp A : ℤ) (op os s : ℕ)
    (hA : 3 ≤ A) (hos : s ≤ os + 1) (hop : op ≤ s)
    (hcp : (0 : ℤ) < (2 : ℤ) ^ s + cp)
    (h : -(-1 : ℤ) * (3 : ℤ) ^ op = (2 : ℤ) ^ s + cp + (3 : ℤ) ^ os * A) :
    False := by
  have hpowos : (0 : ℤ) ≤ (3 : ℤ) ^ os := pow_nonneg (by norm_num) os
  have hstep : (3 : ℤ) ^ os * 3 ≤ (3 : ℤ) ^ os * A :=
    mul_le_mul_of_nonneg_left hA hpowos
  have hsucc : (3 : ℤ) ^ (os + 1) = (3 : ℤ) ^ os * 3 := by ring
  have hmono1 : (3 : ℤ) ^ s ≤ (3 : ℤ) ^ (os + 1) :=
    pow_le_pow_right₀ (by norm_num) hos
  have hmono2 : (3 : ℤ) ^ op ≤ (3 : ℤ) ^ s :=
    pow_le_pow_right₀ (by norm_num) hop
  have hlhs : -(-1 : ℤ) * (3 : ℤ) ^ op = (3 : ℤ) ^ op := by ring
  rw [hlhs] at h
  linarith

/-- Trivial solution, phase `a = -1`: `beta = x`, `-(x) = 1 + A`,
`c' = 3 ^ s - 2 ^ s`, `o' = o_s = s`. -/
theorem trivial_neg_one (x A : ℤ) (s : ℕ)
    (hx : x = -(1 + A)) :
    -x * (3 : ℤ) ^ s = (2 : ℤ) ^ s + ((3 : ℤ) ^ s - (2 : ℤ) ^ s) + (3 : ℤ) ^ s * A := by
  rw [hx]; ring

/-- Trivial solution, phase `a = -2`: `beta = x`, `-x = 2 + A`,
`c' = 2 * (3 ^ (s-1) - 2 ^ (s-1))`, `o' = o_s = s - 1`, for `s ≥ 1`. -/
theorem trivial_neg_two (x A : ℤ) (t : ℕ)
    (hx : x = -(2 + A)) :
    -x * (3 : ℤ) ^ t
      = (2 : ℤ) ^ (t + 1) + 2 * ((3 : ℤ) ^ t - (2 : ℤ) ^ t) + (3 : ℤ) ^ t * A := by
  rw [hx]; ring

/-- Adjusted-excess bound from affordability in logarithmic form.
`L` plays the role of `log2 3` (only `0 < L ≤ 1.585` is used),
affordability is `r + b * L ≤ J - 5.2842`, slope equality is
`b = e + o_s - o_r - o'`, and `o_s - o' ≥ -1`.
Conclusion uses the corrected threshold `3.6992`. -/
theorem excess_ge (L r b J e orr os op : ℝ)
    (hLpos : 0 < L) (hL : L ≤ 1585 / 1000)
    (haff : r + b * L ≤ J - 52842 / 10000)
    (hslope : b = e + os - orr - op)
    (hdiff : -1 ≤ os - op) :
    36992 / 10000 ≤ (orr * L - r) - (e * L - J) := by
  have hbL : b * L = e * L + os * L - orr * L - op * L := by
    rw [hslope]; ring
  have hdiffL : -L ≤ (os - op) * L := by
    have := mul_le_mul_of_nonneg_right hdiff hLpos.le
    calc -L = -1 * L := by ring
      _ ≤ (os - op) * L := this
  have hexp : (os - op) * L = os * L - op * L := by ring
  linarith

/-- Case (I) excess: `o_s = o' = 0` gives the full `5.2842` threshold. -/
theorem excess_ge_case_one (L r b J e orr : ℝ)
    (haff : r + b * L ≤ J - 52842 / 10000)
    (hslope : b = e - orr) :
    52842 / 10000 ≤ (orr * L - r) - (e * L - J) := by
  have hbL : b * L = e * L - orr * L := by
    rw [hslope]; ring
  linarith

end ArbitraryCentreReduction
