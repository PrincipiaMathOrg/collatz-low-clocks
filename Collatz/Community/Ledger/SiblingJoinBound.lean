import Mathlib

namespace CollatzConjecture.SiblingJoinBound

/-- `2 ^ n ≤ 3 ^ n` for naturals. -/
theorem two_pow_le_three_pow (n : ℕ) : 2 ^ n ≤ 3 ^ n :=
  Nat.pow_le_pow_left (by norm_num) n

/-- First RHS term bound: `3 ^ q * 2 ^ p ≤ 3 ^ max p q * 2 ^ min q (p + m)`. -/
theorem term_one (p q m : ℕ) :
    3 ^ q * 2 ^ p ≤ 3 ^ max p q * 2 ^ min q (p + m) := by
  rcases le_total p q with h | h
  · rw [max_eq_right h]
    exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by norm_num)
      (le_min h (Nat.le_add_right p m)))
  · rw [max_eq_left h, min_eq_left (le_trans h (Nat.le_add_right p m))]
    have hp : q + (p - q) = p := Nat.add_sub_of_le h
    have h2p : (2 : ℕ) ^ p = 2 ^ q * 2 ^ (p - q) := by
      rw [← pow_add, hp]
    have h3p : (3 : ℕ) ^ p = 3 ^ q * 3 ^ (p - q) := by
      rw [← pow_add, hp]
    calc 3 ^ q * 2 ^ p = (3 ^ q * 2 ^ q) * 2 ^ (p - q) := by
          rw [h2p]; ring
      _ ≤ (3 ^ q * 2 ^ q) * 3 ^ (p - q) :=
          Nat.mul_le_mul_left _ (two_pow_le_three_pow _)
      _ = 3 ^ p * 2 ^ q := by rw [h3p]; ring

/-- Second RHS term bound: `3 ^ p * 2 ^ q ≤ 3 ^ max p q * 2 ^ min q (p + m)`. -/
theorem term_two (p q m : ℕ) :
    3 ^ p * 2 ^ q ≤ 3 ^ max p q * 2 ^ min q (p + m) := by
  rcases le_total p q with h | h
  · rw [max_eq_right h]
    rcases le_total (p + m) q with h2 | h2
    · rw [min_eq_right h2]
      have hq1 : p + m + (q - (p + m)) = q := Nat.add_sub_of_le h2
      have hq2 : p + (q - p) = q := Nat.add_sub_of_le h
      have hfac : 2 ^ (q - (p + m)) ≤ 3 ^ (q - p) :=
        le_trans (pow_le_pow_right₀ (by norm_num)
          (Nat.sub_le_sub_left (Nat.le_add_right p m) q))
          (two_pow_le_three_pow _)
      have h2q : (2 : ℕ) ^ q = 2 ^ (p + m) * 2 ^ (q - (p + m)) := by
        rw [← pow_add, hq1]
      have h3q : (3 : ℕ) ^ q = 3 ^ p * 3 ^ (q - p) := by
        rw [← pow_add, hq2]
      calc 3 ^ p * 2 ^ q = (3 ^ p * 2 ^ (p + m)) * 2 ^ (q - (p + m)) := by
            rw [h2q]; ring
        _ ≤ (3 ^ p * 2 ^ (p + m)) * 3 ^ (q - p) :=
            Nat.mul_le_mul_left _ hfac
        _ = 3 ^ q * 2 ^ (p + m) := by rw [h3q]; ring
    · rw [min_eq_left h2]
      exact Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by norm_num) h)
  · rw [max_eq_left h, min_eq_left (le_trans h (Nat.le_add_right p m))]

/-- Abstract pointwise sibling join bound.  Naturals `h m d e p q`, integers
`B D w` with `|B| ≤ 3 ^ p`, `|D| ≤ 3 ^ q`, `A = 3 ^ (h + 2 + d)`,
`C = 2 ^ m * 3 ^ e`, `(A * w + B) * 2 ^ q = (C * w + D) * 2 ^ p` and
`A * 2 ^ q ≠ C * 2 ^ p` imply `|w| ≤ 2 * 3 ^ max p q`.
No Step/S-membership is claimed; this is the abstract bracket estimate only. -/
theorem sibling_join_bound {h m d e p q : ℕ} {B D w : ℤ}
    (hB : |B| ≤ (3 : ℤ) ^ p) (hD : |D| ≤ (3 : ℤ) ^ q)
    (heq : ((3 : ℤ) ^ (h + 2 + d) * w + B) * 2 ^ q
      = ((2 : ℤ) ^ m * 3 ^ e * w + D) * 2 ^ p)
    (hne : (3 : ℤ) ^ (h + 2 + d) * 2 ^ q ≠ (2 : ℤ) ^ m * 3 ^ e * 2 ^ p) :
    |w| ≤ 2 * 3 ^ max p q := by
  -- The bracket `K`, nonzero by hypothesis.
  set K : ℤ := (3 : ℤ) ^ (h + 2 + d) * 2 ^ q - (2 : ℤ) ^ m * 3 ^ e * 2 ^ p with hKdef
  have hKne : K ≠ 0 := sub_ne_zero.mpr hne
  have hid : w * K = D * 2 ^ p - B * 2 ^ q := by
    rw [hKdef]; linear_combination heq
  -- `2 ^ min q (p + m)` divides the bracket, so it lower-bounds `|K|`.
  have hKlower : (2 : ℤ) ^ min q (p + m) ≤ |K| := by
    have hC : (2 : ℤ) ^ m * 3 ^ e * 2 ^ p = (2 : ℤ) ^ (p + m) * 3 ^ e := by
      rw [pow_add]; ring
    rcases le_total q (p + m) with hle | hle
    · rw [min_eq_left hle]
      have hpow : (2 : ℤ) ^ (p + m) = 2 ^ q * 2 ^ (p + m - q) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      have hfac : K = 2 ^ q * ((3 : ℤ) ^ (h + 2 + d) - 2 ^ (p + m - q) * 3 ^ e) := by
        rw [hKdef, hC, hpow]; ring
      have hF : (3 : ℤ) ^ (h + 2 + d) - 2 ^ (p + m - q) * 3 ^ e ≠ 0 := by
        intro hz; apply hKne; rw [hfac, hz, mul_zero]
      calc (2 : ℤ) ^ q = 2 ^ q * 1 := (mul_one _).symm
        _ ≤ 2 ^ q * |(3 : ℤ) ^ (h + 2 + d) - 2 ^ (p + m - q) * 3 ^ e| :=
            mul_le_mul_of_nonneg_left (Int.one_le_abs hF)
              (pow_pos (by norm_num) q).le
        _ = |K| := by
            rw [hfac, abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℤ) < 2) q)]
    · rw [min_eq_right hle]
      have hpow : (2 : ℤ) ^ q = 2 ^ (p + m) * 2 ^ (q - (p + m)) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      have hfac : K = 2 ^ (p + m)
          * (2 ^ (q - (p + m)) * (3 : ℤ) ^ (h + 2 + d) - 3 ^ e) := by
        rw [hKdef, hC, hpow]; ring
      have hF : 2 ^ (q - (p + m)) * (3 : ℤ) ^ (h + 2 + d) - 3 ^ e ≠ 0 := by
        intro hz; apply hKne; rw [hfac, hz, mul_zero]
      calc (2 : ℤ) ^ (p + m) = 2 ^ (p + m) * 1 := (mul_one _).symm
        _ ≤ 2 ^ (p + m) * |2 ^ (q - (p + m)) * (3 : ℤ) ^ (h + 2 + d) - 3 ^ e| :=
            mul_le_mul_of_nonneg_left (Int.one_le_abs hF)
              (pow_pos (by norm_num) (p + m)).le
        _ = |K| := by
            rw [hfac, abs_mul,
              abs_of_pos (pow_pos (by norm_num : (0 : ℤ) < 2) (p + m))]
  -- RHS bound.
  have hRHS : |D * 2 ^ p - B * 2 ^ q| ≤ (3 : ℤ) ^ q * 2 ^ p + (3 : ℤ) ^ p * 2 ^ q := by
    calc |D * 2 ^ p - B * 2 ^ q| ≤ |D * 2 ^ p| + |B * 2 ^ q| := abs_sub _ _
      _ = |D| * 2 ^ p + |B| * 2 ^ q := by
          rw [abs_mul, abs_mul,
            abs_of_pos (pow_pos (by norm_num : (0 : ℤ) < 2) p),
            abs_of_pos (pow_pos (by norm_num : (0 : ℤ) < 2) q)]
      _ ≤ (3 : ℤ) ^ q * 2 ^ p + (3 : ℤ) ^ p * 2 ^ q :=
          add_le_add
            (mul_le_mul_of_nonneg_right hD (pow_pos (by norm_num) p).le)
            (mul_le_mul_of_nonneg_right hB (pow_pos (by norm_num) q).le)
  have hterms : (3 : ℤ) ^ q * 2 ^ p + (3 : ℤ) ^ p * 2 ^ q
      ≤ 2 * 3 ^ max p q * 2 ^ min q (p + m) := by
    calc (3 : ℤ) ^ q * 2 ^ p + (3 : ℤ) ^ p * 2 ^ q
        ≤ (3 : ℤ) ^ max p q * 2 ^ min q (p + m)
          + (3 : ℤ) ^ max p q * 2 ^ min q (p + m) :=
          add_le_add (by exact_mod_cast term_one p q m)
            (by exact_mod_cast term_two p q m)
      _ = 2 * 3 ^ max p q * 2 ^ min q (p + m) := by ring
  -- Combine and cancel the positive power of two.
  have hmul : |w| * (2 : ℤ) ^ min q (p + m)
      ≤ (2 * 3 ^ max p q) * 2 ^ min q (p + m) := by
    calc |w| * (2 : ℤ) ^ min q (p + m) ≤ |w| * |K| :=
          mul_le_mul_of_nonneg_left hKlower (abs_nonneg w)
      _ = |D * 2 ^ p - B * 2 ^ q| := by rw [← abs_mul, hid]
      _ ≤ 2 * 3 ^ max p q * 2 ^ min q (p + m) := le_trans hRHS hterms
      _ = (2 * 3 ^ max p q) * 2 ^ min q (p + m) := by ring
  exact le_of_mul_le_mul_right hmul
    (pow_pos (by norm_num : (0 : ℤ) < 2) (min q (p + m)))

end CollatzConjecture.SiblingJoinBound
